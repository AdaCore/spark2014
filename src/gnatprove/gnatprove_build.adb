with Ada.Directories;
with Ada.Environment_Variables;
with Ada.Exceptions;        use Ada.Exceptions;
with Ada.Strings.Hash;
with Ada.Strings.Unbounded; use Ada.Strings.Unbounded;
with Ada.Text_IO;
with Call;                  use Call;
with Configuration;         use Configuration;
with Graphs;
with GPR2.Build;
with GPR2.Build.Actions.Process.Compile.Ada.Analysis;
with GPR2.Build.Actions.Process.Compile.Ada.Data_Rep;
with GPR2.Build.Actions.Process.Compile.Ada.Global_Gen;
with GPR2.Build.Compilation_Unit.Maps;
with GPR2.Build.Actions_Scheduler;
with GPR2.Build.Actions_Scheduler.JSON;
with GPR2.Build.Source;
with GPR2.Build.Tree_Db;
with GPR2.Build.View_Db;
with GPR2.Path_Name;
with GPR2.Project.View;
with GNAT.OS_Lib;
with GNAT.Strings;          use GNAT.Strings;
with GNATCOLL.JSON;         use GNATCOLL.JSON;
with GNATCOLL.Tribooleans;
with GNATCOLL.Utils;        use GNATCOLL.Utils;
with Named_Semaphores;      use Named_Semaphores;
with String_Utils;          use String_Utils;
with VC_Kinds;              use VC_Kinds;

package body Gnatprove_Build is

   use type GNAT.OS_Lib.Process_Id;

   function Spawn_VC_Server
     (Tree : Project.Tree.Object) return GNAT.OS_Lib.Process_Id;
   --  Set GNATPROVE_SOCKET and spawn a Why3 VC server unless an external
   --  server was requested. Return Invalid_Pid if no process was spawned.

   function Non_Blocking_Spawn
     (Command : String; Arguments : String_Lists.List)
      return GNAT.OS_Lib.Process_Id;
   --  Spawn a process in a non-blocking way

   procedure Write_Why3_Conf_File
     (Obj_Dir : Path_Name.Object; Lib_Obj_Dir : String);
   --  Write the Why3 conf file to process prover configuration

   function Create_Object_Path_File (Tree : Project.Tree.Object) return String;
   --  Create the object path file which contains the object dirs of all
   --  projects and is passed to gnat2why (second phase) via -gnateO switch.
   --  The result of this function is the file name of the temp file.  The
   --  caller is responsible for cleanup (deleting) this file.

   function Unit_Key (Unit : GPR2.Build.Compilation_Unit.Object) return String;
   --  Return a stable key for sets of compilation units. Unit names are not
   --  unique across aggregate project roots.

   procedure Include_Unit
     (Units : in out Unit_Set; Unit : GPR2.Build.Compilation_Unit.Object);
   --  Add Unit to Units

   function Ensure_Object_Directory
     (View : GPR2.Project.View.Object) return Boolean;
   --  Create View's object directory before scheduling custom actions. Return
   --  False if creation fails.

   function To_GPR_Unit_Map
     (Units : Unit_Set) return GPR2.Build.Compilation_Unit.Maps.Map;
   --  Convert Units for GPR2 APIs that still expect a unit-name map

   type Edge_Colour_T is (No_Colour);
   pragma Unreferenced (No_Colour);

   package Unit_Graphs is new
     Graphs
       (Vertex_Key   => GPR2.Build.Compilation_Unit.Object,
        Edge_Colours => Edge_Colour_T,
        Null_Key     => GPR2.Build.Compilation_Unit.Undefined,
        Key_Hash     => Unit_Hash,
        Test_Key     => Unit_Equal);

   Unit_Dependency_Graph : Unit_Graphs.Graph := Unit_Graphs.Create;

   procedure Full_Deps (Tree : Project.Tree.Object);
   --  Compute full (transitive) dependencies for all units in Tree and store
   --  them in the internal Unit_Dependency_Graph. Must be called before any
   --  analysis actions are added.

   ------------------
   -- Include_Unit --
   ------------------

   procedure Include_Unit
     (Units : in out Unit_Set; Unit : GPR2.Build.Compilation_Unit.Object) is
   begin
      Units.Include (Unit);
   end Include_Unit;

   -----------------------------
   -- Ensure_Object_Directory --
   -----------------------------

   function Ensure_Object_Directory
     (View : GPR2.Project.View.Object) return Boolean
   is
      Dir : constant String := View.Object_Directory.String_Value;
   begin
      return Dir = "" or else Create_Dir_And_Parents (Dir);
   end Ensure_Object_Directory;

   ---------------------
   -- To_GPR_Unit_Map --
   ---------------------

   function To_GPR_Unit_Map
     (Units : Unit_Set) return GPR2.Build.Compilation_Unit.Maps.Map
   is
      Result : GPR2.Build.Compilation_Unit.Maps.Map;
   begin
      for Unit of Units loop
         if not Result.Contains (Unit.Name) then
            Result.Insert (Unit.Name, Unit);
         end if;
      end loop;
      return Result;
   end To_GPR_Unit_Map;

   --------------
   -- Unit_Key --
   --------------

   function Unit_Key (Unit : GPR2.Build.Compilation_Unit.Object) return String
   is
      Index_Image : constant String := Unit.Main_Part.Index'Image;
   begin
      return
        Unit.Main_Part.Source.String_Value
        & "@"
        & Index_Image (Index_Image'First + 1 .. Index_Image'Last);
   end Unit_Key;

   ---------------
   -- Unit_Hash --
   ---------------

   function Unit_Hash
     (Unit : GPR2.Build.Compilation_Unit.Object) return Hash_Type
   is (Ada.Strings.Hash (Unit_Key (Unit)));

   ----------------
   -- Unit_Equal --
   ----------------

   function Unit_Equal
     (Left, Right : GPR2.Build.Compilation_Unit.Object) return Boolean
   is (Unit_Key (Left) = Unit_Key (Right));

   -----------------------------
   -- Create_Object_Path_File --
   -----------------------------

   function Create_Object_Path_File (Tree : Project.Tree.Object) return String
   is
      use Ada.Text_IO;
      File : File_Type;
      Name : constant String :=
        Ada.Directories.Compose
          (Configuration.Artifact_Dir (Tree).String_Value,
           Name      => "obj_path",
           Extension => "tmp");
   begin
      --  ??? Possibly this needs to change for aggregate projects: one file
      --  per aggregate.
      Create (File, Name => Name);
      for Prj of Tree.Ordered_Views loop
         if Prj.Kind in With_Object_Dir_Kind then
            if Prj.Is_Library then
               declare
                  Lib_Dir    : Path_Name.Object renames
                    Prj.Library_Ali_Directory;
                  Target_Dir : constant Path_Name.Object :=
                    (if Prj.Is_Externally_Built
                     then Lib_Dir.Compose (Tree.Subdirs, Directory => True)
                     else Lib_Dir);
               begin
                  Put_Line (File, Target_Dir.String_Value);
               end;
            else
               Put_Line (File, Prj.Object_Directory.String_Value);
            end if;
         end if;
      end loop;
      Close (File);
      return Name;
   end Create_Object_Path_File;

   -----------------------------
   -- Flow_Analysis_And_Proof --
   -----------------------------
   procedure Flow_Analysis_And_Proof
     (Tree              : Project.Tree.Object;
      SPARK_Error_Files : out String_Lists.List;
      Analyzed_Units    : out Unit_Set;
      Success           : out Boolean;
      Make_JS           : in out GPR2.Build.Jobserver.Object)
   is
      Act_Sched         : GPR2.Build.Actions_Scheduler.JSON.Object;
      Exec_Opts         : GPR2.Build.Actions_Scheduler.Options;
      Id                : GNAT.OS_Lib.Process_Id := GNAT.OS_Lib.Invalid_Pid;
      Why3_Semaphore    : Semaphore;
      Semaphore_Created : Boolean := False;
      use type GPR2.Build.Actions_Scheduler.Execution_Status;

      procedure Cleanup;
      --  Delete temp files, close semaphore, kill VC server

      procedure Report_Semaphore_Error (Error : Exception_Occurrence);
      --  Report an error and record that the run failed

      function Insert_Actions
        (Mains             : Unit_Set;
         Selected_Units    : Unit_Set;
         SPARK_Error_Files : in out String_Lists.List;
         Analyzed_Units    : in out Unit_Set) return Boolean;
      --  Build the DAG of actions for global gen and analysis. Analyzed_Units
      --  collects the units for which an analysis action was queued.
      --  Return False if an object directory cannot be created.

      Object_Path_File : constant String := Create_Object_Path_File (Tree);

      ----------------------------
      -- Report_Semaphore_Error --
      ----------------------------

      procedure Report_Semaphore_Error (Error : Exception_Occurrence) is
      begin
         Ada.Text_IO.Put_Line
           (Ada.Text_IO.Standard_Error, Exception_Message (Error));
         Success := False;
      end Report_Semaphore_Error;

      -------------
      -- Cleanup --
      -------------

      procedure Cleanup is
      begin
         if Id /= GNAT.OS_Lib.Invalid_Pid then
            GNAT.OS_Lib.Kill (Id, Hard_Kill => False);
            declare
               Pid    : GNAT.OS_Lib.Process_Id;
               Unused : Boolean;
            begin
               --  Wait for the killed process to gently terminate and for
               --  the underlying resources to be reclaimed.

               GNAT.OS_Lib.Wait_Process (Pid, Unused);
               pragma Assert (Pid = Id);
            end;
         end if;
         if Semaphore_Created then
            begin
               Close (Why3_Semaphore);
            exception
               when Error : Semaphore_Error =>
                  Report_Semaphore_Error (Error);
            end;
            begin
               Delete (Semaphore_Name, Missing_OK => True);
            exception
               when Error : Semaphore_Error =>
                  Report_Semaphore_Error (Error);
            end;
         end if;
         if not Configuration.Debug then
            Tree.Artifacts_Database.Clear_Temp_Files;
            for File of Opt_File_Set loop
               Ada.Directories.Delete_File (File);
            end loop;
            Ada.Directories.Delete_File (Object_Path_File);
         end if;
      end Cleanup;

      --------------------
      -- Insert_Actions --
      --------------------

      function Insert_Actions
        (Mains             : Unit_Set;
         Selected_Units    : Unit_Set;
         SPARK_Error_Files : in out String_Lists.List;
         Analyzed_Units    : in out Unit_Set) return Boolean
      is
         To_Analyze    : Unit_Set;
         To_Global_Gen : Unit_Set;

         package Global_Gen renames
           GPR2.Build.Actions.Process.Compile.Ada.Global_Gen;

         package Data_Rep renames
           GPR2.Build.Actions.Process.Compile.Ada.Data_Rep;

         package Analysis renames
           GPR2.Build.Actions.Process.Compile.Ada.Analysis;

         function All_Project_Units return Unit_Set;
         --  Return all the units of all projects

         procedure Add_Deps (Sources : Unit_Set; Target : in out Unit_Set);
         --  Helper to add all dependencies of the units in Sources to
         --  Target.

         -----------------------
         -- All_Project_Units --
         -----------------------

         function All_Project_Units return Unit_Set is
            Result : Unit_Set;
         begin
            for Cursor in
              Tree.Iterate
                (Status =>
                   [GPR2.Project.S_Externally_Built =>
                      GNATCOLL.Tribooleans.False])
            loop
               declare
                  View : constant GPR2.Project.View.Object :=
                    GPR2.Project.Tree.Element (Cursor);
               begin
                  if View.Kind in GPR2.With_Source_Dirs_Kind then
                     for Unit of View.Own_Units loop
                        Include_Unit (Result, Unit);
                     end loop;
                  end if;
               end;
            end loop;
            return Result;
         end All_Project_Units;

         --------------
         -- Add_Deps --
         --------------

         procedure Add_Deps (Sources : Unit_Set; Target : in out Unit_Set) is
         begin
            for Unit of Sources loop
               --  Add all dependencies using the graph's out-neighbors
               declare
                  V_Id      : constant Unit_Graphs.Vertex_Id :=
                    Unit_Graphs.Get_Vertex (Unit_Dependency_Graph, Unit);
                  Neighbors : constant Unit_Graphs.Vertex_Collection_T :=
                    Unit_Graphs.Get_Collection
                      (Unit_Dependency_Graph,
                       V_Id,
                       Unit_Graphs.Out_Neighbours);
               begin
                  for Dep_V_Id of Neighbors loop
                     declare
                        Dep : constant GPR2.Build.Compilation_Unit.Object :=
                          Unit_Graphs.Get_Key
                            (Unit_Dependency_Graph, Dep_V_Id);
                     begin
                        Include_Unit (Target, Dep);
                     end;
                  end loop;
               end;
            end loop;
         end Add_Deps;

      begin
         if Configuration.All_Projects and then Selected_Units.Is_Empty then
            To_Analyze := All_Project_Units;
            To_Global_Gen := To_Analyze;
         elsif not Selected_Units.Is_Empty then
            To_Analyze := Selected_Units;
            To_Global_Gen := Selected_Units;
            Add_Deps (To_Analyze, To_Global_Gen);
         elsif not Mains.Is_Empty then
            To_Analyze := Mains;
            Add_Deps (Mains, To_Analyze);
            To_Global_Gen := To_Analyze;
         else
            To_Analyze := All_Project_Units;
            To_Global_Gen := To_Analyze;
         end if;

         for Elt of To_Global_Gen loop
            declare
               Owning : GPR2.Project.View.Object renames Elt.Owning_View;
            begin
               if (not No_Subprojects
                   or else Tree.Namespace_Root_Projects.Contains (Owning))
                 and then not Owning.Is_Externally_Built
               then
                  if not Ensure_Object_Directory (Owning) then
                     return False;
                  end if;
                  declare
                     GG_Act : Global_Gen.Object;
                  begin
                     GG_Act.Initialize (Elt);
                     if not Tree.Artifacts_Database.Add_Action (GG_Act) then
                        pragma
                          Assert
                            (False,
                             "Error adding Global_Gen action for unit "
                             & String (Elt.Name));
                     else
                        SPARK_Error_Files.Append
                          (GG_Act
                             .Error_File
                             .Path
                             .Virtual_File
                             .Display_Full_Name);
                     end if;
                  end;

                  if Data_Rep.Applicable (Elt) then
                     declare
                        Data_Rep_Action : Data_Rep.Object;
                     begin
                        Data_Rep_Action.Initialize (Elt);
                        if not Tree.Artifacts_Database.Add_Action
                                 (Data_Rep_Action)
                        then
                           pragma
                             Assert
                               (False,
                                "Error adding Data_Rep action for unit "
                                & String (Elt.Name));
                        end if;
                     end;
                  end if;
               end if;
            end;
         end loop;
         for Elt of To_Analyze loop
            declare
               Owning : GPR2.Project.View.Object renames Elt.Owning_View;
            begin
               if (not No_Subprojects
                   or else Tree.Namespace_Root_Projects.Contains (Owning))
                 and then not Owning.Is_Externally_Built
               then
                  if not Ensure_Object_Directory (Owning) then
                     return False;
                  end if;
                  declare
                     Analysis_Act : Analysis.Object;
                     Elt_Set      : Unit_Set;
                     Unit_Deps    : Unit_Set;
                  begin
                     --  Build the set of units for which we will need the
                     --  .ali files.
                     Include_Unit (Elt_Set, Elt);
                     Add_Deps (Elt_Set, Unit_Deps);

                     Analysis_Act.Initialize
                       (Elt, Object_Path_File, To_GPR_Unit_Map (Unit_Deps));
                     if not Tree.Artifacts_Database.Add_Action (Analysis_Act)
                     then
                        pragma
                          Assert
                            (False,
                             "Error adding Analysis action for unit "
                             & String (Elt.Name));
                     else
                        --  Record the analyzed unit at queue time. Its .spark
                        --  file may not exist if the action fails at runtime;
                        --  callers must check existence before use.
                        Include_Unit (Analyzed_Units, Elt);
                     end if;
                  end;
               end if;
            end;
         end loop;

         return True;
      end Insert_Actions;

   begin
      Success := False;
      Act_Sched.Set_JSON_File
        (Path_Name.Compose
           (Configuration.Artifact_Dir (Tree),
            "gnatprove_build.json",
            Directory => True));
      if Configuration.Mode in GPM_All | GPM_Prove then
         Id := Spawn_VC_Server (Tree);
         if Why3_Server = "" and then Id = GNAT.OS_Lib.Invalid_Pid then
            return;
         end if;
         if Use_Semaphores then
            Delete (Semaphore_Name, Missing_OK => True);
            Create (Semaphore_Name, Max_Why3_Processes, Why3_Semaphore);
            Semaphore_Created := True;
            Ada.Environment_Variables.Set
              ("GNATPROVE_SEMAPHORE", Semaphore_Name);
         end if;
      end if;
      if Configuration.Debug then
         Exec_Opts.Keep_Temp_Files := True;
      end if;
      if Configuration.Continue_On_Error then
         Exec_Opts.Stop_On_Fail := False;
      end if;
      if Configuration.Force then
         Exec_Opts.Force := True;
      end if;

      Exec_Opts.Jobs := Configuration.Parallel;

      --  The prover support libraries are compiled once, into the root
      --  project's object directory (see Prepare_Prover_Lib). Every generated
      --  why3.conf must point the Coq command at that single location,
      --  regardless of the object directory it is written into. An aggregate
      --  or abstract root project has no object directory; Coq is unsupported
      --  for such a tree anyway, so pass the empty string.
      declare
         Root        : constant Project.View.Object := Tree.Root_Project;
         Lib_Obj_Dir : constant String :=
           (if Root.Kind in With_Object_Dir_Kind
            then Root.Object_Directory.String_Value
            else "");
      begin
         Write_Why3_Conf_File (Configuration.Artifact_Dir (Tree), Lib_Obj_Dir);
         for Prj of Tree.Ordered_Views loop
            if Prj.Kind in With_Object_Dir_Kind
              and then not Prj.Is_Externally_Built
            then
               if not Ensure_Object_Directory (Prj) then
                  return;
               end if;
               Write_Why3_Conf_File (Prj.Object_Directory, Lib_Obj_Dir);
            end if;
         end loop;
      end;

      Full_Deps (Tree);

      --  Decide which units to analyze
      declare
         Main_Units      : Unit_Set;
         Selected_Units  : Unit_Set;
         Requested_Units : GPR2.Build.Compilation_Unit.Maps.Map renames
           Configuration.CL_Units.all;
      begin
         if not Requested_Units.Is_Empty then
            if Configuration.Only_Given or else Configuration.All_Projects then
               for Unit of Requested_Units loop
                  Include_Unit (Selected_Units, Unit);
               end loop;
            else
               for Unit of Requested_Units loop
                  Include_Unit (Main_Units, Unit);
               end loop;
            end if;
         else
            for NRP of Tree.Namespace_Root_Projects loop
               for Main of NRP.Mains loop
                  declare
                     Source : constant GPR2.Build.Source.Object :=
                       Main.View.Visible_Source (Main.Source);
                     Unit   : Build.Compilation_Unit.Object;
                  begin
                     if Source.Language = Ada_Language then
                        Unit :=
                          Main.View.Own_Unit
                            (Source.Units.Element (Main.Index).Name);
                        if Unit.Is_Defined then
                           --  The "mains" iterated over here are as they
                           --  appear in the project file, so there might be
                           --  duplicates. We use "include" here to protect
                           --  against that.
                           Include_Unit (Main_Units, Unit);
                        end if;
                     end if;
                  end;
               end loop;
            end loop;
         end if;
         if not Insert_Actions
                  (Main_Units,
                   Selected_Units,
                   SPARK_Error_Files,
                   Analyzed_Units)
         then
            return;
         end if;
      end;

      --  Prepare proof inputs once per object directory, including when all
      --  of its analysis actions are up to date. Signature construction does
      --  not perform this setup, so it can be used for read-only queries.
      declare
         Prepared : Dir_Name_Sets.Set;
      begin
         for Unit of Analyzed_Units loop
            declare
               Dir      : constant String :=
                 Unit.Owning_View.Object_Directory.String_Value;
               Position : Dir_Name_Sets.Cursor;
               Inserted : Boolean;
            begin
               Prepared.Insert (Dir, Position, Inserted);
               if Inserted
                 and then not Configuration.Prepare_Proof_Inputs (Dir)
               then
                  return;
               end if;
            end;
         end loop;
      end;

      Success :=
        Tree.Artifacts_Database.Execute (Act_Sched, Exec_Opts, Make_JS)
        = GPR2.Build.Actions_Scheduler.Success;

   --  ??? Delete why3 conf files.
   --  ??? In debug mode, output should not be buffered.

   exception
      when Error : Semaphore_Error =>
         Report_Semaphore_Error (Error);
   finally
      Cleanup;
   end Flow_Analysis_And_Proof;

   ---------------
   -- Full_Deps --
   ---------------

   procedure Full_Deps (Tree : Project.Tree.Object) is
      use type GPR2.Project.View.Object;

      All_Units : Unit_Set;

      function Find_Namespace_Root
        (Unit : GPR2.Build.Compilation_Unit.Object)
         return GPR2.Project.View.Object;
      --  Return the namespace root through which Unit is visible, or
      --  Undefined if no namespace root exposes the unit.

      function Dependency
        (Unit : GPR2.Build.Compilation_Unit.Object; Dep_Name : GPR2.Name_Type)
         return GPR2.Build.Compilation_Unit.Object;
      --  Return the dependency named Dep_Name in Unit's namespace. Some
      --  units are not exposed by a namespace root in GPR2's view database.

      -------------------------
      -- Find_Namespace_Root --
      -------------------------

      function Find_Namespace_Root
        (Unit : GPR2.Build.Compilation_Unit.Object)
         return GPR2.Project.View.Object is
      begin
         for NRP of Tree.Namespace_Root_Projects loop
            if NRP.Kind in GPR2.With_Object_Dir_Kind then
               declare
                  View_DB : constant GPR2.Build.View_Db.Object :=
                    Tree.Artifacts_Database (NRP);
               begin
                  if View_DB.Source_Option >= Sources_Units
                    and then View_DB.Has_Compilation_Unit (Unit.Name)
                    and then
                      Unit_Equal (View_DB.Compilation_Unit (Unit.Name), Unit)
                  then
                     return NRP;
                  end if;
               end;
            end if;
         end loop;

         return GPR2.Project.View.Undefined;
      end Find_Namespace_Root;

      ----------------
      -- Dependency --
      ----------------

      function Dependency
        (Unit : GPR2.Build.Compilation_Unit.Object; Dep_Name : GPR2.Name_Type)
         return GPR2.Build.Compilation_Unit.Object
      is
         Root : constant GPR2.Project.View.Object :=
           Find_Namespace_Root (Unit);
      begin
         --  The search may fail for units owned by ordinary withed projects;
         --  GPR2 only accepts real namespace roots for unit lookup.
         if Root.Is_Defined and then Root.Kind in GPR2.With_Object_Dir_Kind
         then
            declare
               View_DB : constant GPR2.Build.View_Db.Object :=
                 Tree.Artifacts_Database (Root);
            begin
               if View_DB.Source_Option >= Sources_Units
                 and then View_DB.Has_Compilation_Unit (Dep_Name)
               then
                  return View_DB.Compilation_Unit (Dep_Name);
               end if;
            end;
         end if;

         for Candidate of All_Units loop
            if Candidate.Name = Dep_Name
              and then Candidate.Owning_View = Unit.Owning_View
            then
               return Candidate;
            end if;
         end loop;

         declare
            Result : GPR2.Build.Compilation_Unit.Object :=
              GPR2.Build.Compilation_Unit.Undefined;
         begin
            for Candidate of All_Units loop
               if Candidate.Name = Dep_Name then
                  if Result.Is_Defined then
                     return GPR2.Build.Compilation_Unit.Undefined;
                  else
                     Result := Candidate;
                  end if;
               end if;
            end loop;

            return Result;
         end;
      end Dependency;
   begin
      --  Clear previous state
      Unit_Dependency_Graph := Unit_Graphs.Create;

      --  Collect all units and add them as vertices to the graph
      for Cursor in
        Tree.Iterate
          (Status =>
             [GPR2.Project.S_Externally_Built => GNATCOLL.Tribooleans.False])
      loop
         declare
            View : constant GPR2.Project.View.Object :=
              GPR2.Project.Tree.Element (Cursor);
         begin
            if View.Kind in GPR2.With_Source_Dirs_Kind then
               for Unit of View.Own_Units loop
                  if Unit.Is_Defined then
                     if not All_Units.Contains (Unit) then
                        Include_Unit (All_Units, Unit);
                        Unit_Graphs.Add_Vertex (Unit_Dependency_Graph, Unit);
                     end if;
                  end if;
               end loop;
            end if;
         end;
      end loop;

      --  Add edges based on Known_Dependencies
      for U of All_Units loop
         for Dep_Name of U.Known_Dependencies loop
            declare
               Dep : constant GPR2.Build.Compilation_Unit.Object :=
                 Dependency (U, Dep_Name);
            begin
               if Dep.Is_Defined and then All_Units.Contains (Dep) then
                  Unit_Graphs.Add_Edge (Unit_Dependency_Graph, U, Dep);
               end if;
            end;
         end loop;
      end loop;

      --  Compute transitive closure using the Close method
      Unit_Graphs.Close (Unit_Dependency_Graph);

   end Full_Deps;

   ------------------------
   -- Non_Blocking_Spawn --
   ------------------------

   function Non_Blocking_Spawn
     (Command : String; Arguments : String_Lists.List)
      return GNAT.OS_Lib.Process_Id
   is
      Executable : GNAT.OS_Lib.String_Access :=
        GNAT.OS_Lib.Locate_Exec_On_Path (Command);
      Args       : GNAT.OS_Lib.Argument_List :=
        Argument_List_Of_String_List (Arguments);
      Proc       : GNAT.OS_Lib.Process_Id;
   begin
      if Executable = null then
         Ada.Text_IO.Put_Line
           (Ada.Text_IO.Standard_Error,
            "Could not find executable " & Command);
         Free (Args);
         return GNAT.OS_Lib.Invalid_Pid;
      end if;
      if Debug then
         Ada.Text_IO.Put (Executable.all);
         for Arg of Args loop
            Ada.Text_IO.Put (" " & Arg.all);
         end loop;
         Ada.Text_IO.New_Line;
      end if;
      Proc := GNAT.OS_Lib.Non_Blocking_Spawn (Executable.all, Args);
      Free (Args);
      Free (Executable);
      if Proc = GNAT.OS_Lib.Invalid_Pid then
         Ada.Text_IO.Put_Line
           (Ada.Text_IO.Standard_Error,
            "Could not spawn executable " & Command);
      end if;
      return Proc;
   end Non_Blocking_Spawn;

   ---------------------
   -- Spawn_VC_Server --
   ---------------------

   function Spawn_VC_Server
     (Tree : Project.Tree.Object) return GNAT.OS_Lib.Process_Id
   is
      Args : String_Lists.List;
      Cur  : constant String := Ada.Directories.Current_Directory;
      Id   : GNAT.OS_Lib.Process_Id := GNAT.OS_Lib.Invalid_Pid;
   begin
      if Why3_Server = "" then
         Ada.Directories.Set_Directory (Artifact_Dir (Tree).String_Value);
         Args.Append ("-j");
         Args.Append (Image (Parallel, 1));
         Args.Append ("--socket");
         Args.Append (Socket_Name.all);
         if Debug then
            Args.Append ("--logging");
         end if;
         Id := Non_Blocking_Spawn ("why3server", Args);
         Ada.Directories.Set_Directory (Cur);
         Ada.Environment_Variables.Set ("GNATPROVE_SOCKET", Socket_Name.all);
      else
         Ada.Environment_Variables.Set ("GNATPROVE_SOCKET", Why3_Server);
      end if;
      return Id;
   end Spawn_VC_Server;

   --------------------------
   -- Write_Why3_Conf_File --
   --------------------------

   procedure Write_Why3_Conf_File
     (Obj_Dir : Path_Name.Object; Lib_Obj_Dir : String)
   is
      use Ada.Text_IO;

      --  [Lib_Obj_Dir] is the directory into which the prover support
      --  libraries (currently only Coq's) have been compiled, i.e. the root
      --  project's object directory. The Coq command in "gnatprove.conf" marks
      --  this location with [Root_Obj_Dir_Marker], which we expand here. It is
      --  empty when the root project has no object directory, in which case
      --  the marker is left in place.

      --  Here we read the "gnatprove.conf" file and generate from it
      --  the "why3.conf" file. This comment defines the structure of the
      --  "gnatprove.conf" file.
      --  Note that we leave many fields uncommented here because they map
      --  directly to why3 fields.
      --
      --  gnatprove.conf =
      --    { magic    : int,
      --      memlimit : int,
      --      provers  : list prover,
      --      editors  : list editor
      --    }
      --
      --  "magic" and "memlimit" map directly to the entries in Why3.conf in
      --  the [main] section.
      --
      --  prover =
      --    { executable : string,
      --      args       : list string,
      --      args_steps : list string,
      --      driver     : string,
      --      name       : string,
      --      shortcut   : string,
      --      version    : string
      --    }
      --
      --    "driver", "name", "shortcut", "version" map directly to why3.conf
      --    keys for a prover. "executable" is just the name of the binary to
      --    be run. "args" are all the arguments for a run without a step
      --    limit. "args_steps" are the *extra* arguments that need to be
      --    provided for a steps limit to be active.
      --
      --  editor =
      --    { title      : string,
      --      name       : string,
      --      executable : string,
      --      args       : list string
      --    }
      --
      --  "title" maps to the name of the editor used in the title of the
      --  section, e.g. for "[editor coqide]" the title would be "coqide".
      --  "name" maps to the why3.conf key. "executable" is just the name of
      --  the binary, and "args" the arguments that need to be provided.

      File : File_Type;

      Root_Obj_Dir_Marker : constant String := "@ROOT_OBJ_DIR@";
      --  Placeholder used in "gnatprove.conf" for the root object directory.
      --  Not a Why3 "%" pattern, so that expanding it leaves the patterns of
      --  other provers untouched.

      procedure Start_Section (Name : String);
      --  Start a section in the why3.conf file

      procedure Set_Key_Value (Key, Value : String);
      --  Write a line 'key = "value"' to the why3.conf file. [Value] is
      --  escaped, so it may contain double quotes or backslashes.

      procedure Set_Key_Value_Int (Key : String; Value : Integer);
      --  Same, but for Integers. We do not use overloading, because in
      --  connection with the overloading of JSON API, this will require type
      --  annotations.

      procedure Set_Key_Value_Bool (Key : String; Value : Boolean);
      --  Same, but for Booleans.

      procedure Write_Prover_Config (Prover : JSON_Value);
      --  Write the config of a prover

      procedure Write_Editor_Config (Editor : JSON_Value);
      --  Write the config of an editor

      function Build_Prover_Command
        (Prover : JSON_Value; Args_Step : Boolean) return String;
      --  Given a prover configuration in JSON, construct the prover command
      --  for why3.conf (with or without steps depending on Args_Step value).

      function Build_Executable (Exec : String) return String;
      --  Build the part of a command that corresponds to the executable. Takes
      --  into account Benchmark mode.

      function Escape_Special (S : String) return String;
      --  Prefix each double quote and each backslash in [S] with a backslash,
      --  the escaping convention of both the "why3.conf" string syntax and
      --  Why3's command-line splitter.

      function Quote_For_Command (Path : String) return String;
      --  Wrap [Path] in double quotes, escaped for Why3's command-line
      --  splitter. Why3 splits the command strings written to "why3.conf" back
      --  into arguments, so a path containing spaces must be quoted to survive
      --  as a single argument. Backslashes must be escaped too: the splitter
      --  accepts only a few characters after a backslash, and rejects the
      --  whole command otherwise.

      ----------------------
      -- Build_Executable --
      ----------------------

      function Build_Executable (Exec : String) return String is

         function Add_Memcached_Wrapper (Cmd : String) return String;
         function Add_Benchmark_Prefix (Cmd : String) return String;

         --------------------------
         -- Add_Benchmark_Prefix --
         --------------------------

         function Add_Benchmark_Prefix (Cmd : String) return String is
         begin
            if Benchmark then
               return "fake_" & Cmd;
            else
               return Cmd;
            end if;
         end Add_Benchmark_Prefix;

         ---------------------------
         -- Add_Memcached_Wrapper --
         ---------------------------

         function Add_Memcached_Wrapper (Cmd : String) return String is
         begin
            if Memcached_Server /= "" then
               --  For file caching the spec holds a directory, so it needs the
               --  same quoting as any other path in the command.

               --  The salt carries both resource limits, so that they are
               --  part of the cache key. Most provers are given neither
               --  limit on their command line: the limits are imposed on
               --  the process instead, and so would otherwise be invisible
               --  to the wrapper. Without them in the key, a run that hit a
               --  limit would keep being replayed even after the user
               --  raised that limit. Both limits are joined into a single
               --  argument, and no time specifier other than "%t" is used,
               --  because any of them also tells why3 that the prover
               --  enforces the time limit itself.

               return
                 "spark_memcached_wrapper %t-%m "
                 & Quote_For_Command (Memcached_Server)
                 & " "
                 & Cmd;
            else
               return Cmd;
            end if;
         end Add_Memcached_Wrapper;

      begin
         return Add_Memcached_Wrapper (Add_Benchmark_Prefix (Exec));
      end Build_Executable;

      --------------------------
      -- Build_Prover_Command --
      --------------------------

      function Build_Prover_Command
        (Prover : JSON_Value; Args_Step : Boolean) return String
      is
         Command  : Unbounded_String;
         Args     : constant JSON_Array := Get (Get (Prover, "args"));
         Args_Add : constant JSON_Array :=
           (if Args_Step
            then Get (Get (Prover, "args_steps"))
            else Get (Get (Prover, "args_time")));

         Obj_Dir_Subst : constant String :=
           (if Lib_Obj_Dir = ""
            then Root_Obj_Dir_Marker
            else Quote_For_Command (Lib_Obj_Dir));
      begin
         Append
           (Command,
            Build_Executable (String'(Get (Get (Prover, "executable")))));
         for Index in 1 .. Length (Args_Add) loop
            Append
              (Command,
               " "
               & Replace
                   (String'(Get (Get (Args_Add, Index))),
                    Root_Obj_Dir_Marker,
                    Obj_Dir_Subst));
         end loop;
         for Index in 1 .. Length (Args) loop
            Append
              (Command,
               " "
               & Replace
                   (String'(Get (Get (Args, Index))),
                    Root_Obj_Dir_Marker,
                    Obj_Dir_Subst));
         end loop;
         return To_String (Command);
      end Build_Prover_Command;

      --------------------
      -- Escape_Special --
      --------------------

      function Escape_Special (S : String) return String is
         Result : Unbounded_String;
      begin
         for C of S loop
            if C in '"' | '\' then
               Append (Result, '\');
            end if;
            Append (Result, C);
         end loop;
         return To_String (Result);
      end Escape_Special;

      -----------------------
      -- Quote_For_Command --
      -----------------------

      function Quote_For_Command (Path : String) return String
      is ('"' & Escape_Special (Path) & '"');

      -------------------
      -- Set_Key_Value --
      -------------------

      procedure Set_Key_Value (Key, Value : String) is
      begin
         Put_Line (File, Key & " = " & '"' & Escape_Special (Value) & '"');
      end Set_Key_Value;

      ------------------------
      -- Set_Key_Value_Bool --
      ------------------------

      procedure Set_Key_Value_Bool (Key : String; Value : Boolean) is
      begin
         Put_Line (File, Key & " = " & (if Value then "true" else "false"));
      end Set_Key_Value_Bool;

      -----------------------
      -- Set_Key_Value_Int --
      -----------------------

      procedure Set_Key_Value_Int (Key : String; Value : Integer) is
      begin
         Put_Line (File, Key & " = " & Integer'Image (Value));
      end Set_Key_Value_Int;

      -------------------
      -- Start_Section --
      -------------------

      procedure Start_Section (Name : String) is
      begin
         Put_Line (File, "[" & Name & "]");
      end Start_Section;

      -------------------------
      -- Write_Editor_Config --
      -------------------------

      procedure Write_Editor_Config (Editor : JSON_Value) is
      begin
         Start_Section ("editor " & Get (Get (Editor, "title")));
         Set_Key_Value ("name", Get (Get (Editor, "name")));
         Set_Key_Value
           ("command", Build_Prover_Command (Editor, Args_Step => False));
      end Write_Editor_Config;

      -------------------------
      -- Write_Prover_Config --
      -------------------------

      procedure Write_Prover_Config (Prover : JSON_Value) is
      begin
         Start_Section ("prover");
         Set_Key_Value
           ("command", Build_Prover_Command (Prover, Args_Step => False));
         if Has_Field (Prover, "args_steps") then
            Set_Key_Value
              ("command_steps",
               Build_Prover_Command (Prover, Args_Step => True));
         end if;
         Set_Key_Value ("driver", Get (Get (Prover, "driver")));
         Set_Key_Value ("name", Get (Get (Prover, "name")));
         Set_Key_Value ("shortcut", Get (Get (Prover, "shortcut")));
         Set_Key_Value ("version", Get (Get (Prover, "version")));
         if Has_Field (Prover, "interactive") then
            Set_Key_Value_Bool
              ("interactive", Get (Get (Prover, "interactive")));
         end if;
         if Has_Field (Prover, "editor") then
            Set_Key_Value ("editor", Get (Get (Prover, "editor")));
         end if;
         if Has_Field (Prover, "in_place") then
            Set_Key_Value_Bool ("in_place", Get (Get (Prover, "in_place")));
         end if;

      end Write_Prover_Config;

      Config : constant JSON_Value :=
        Read_File_Into_JSON (SPARK_Install.Gnatprove_Conf);

      Editors  : constant JSON_Array := Get (Get (Config, "editors"));
      Provers  : constant JSON_Array := Get (Get (Config, "provers"));
      Filename : constant String :=
        Obj_Dir.Compose ("why3.conf", Directory => True).String_Value;

   begin
      Create (File, Out_File, Filename);
      Start_Section ("main");
      Set_Key_Value_Int ("magic", Get (Get (Config, "magic")));
      Set_Key_Value_Int ("memlimit", Get (Get (Config, "memlimit")));
      for Index in 1 .. Length (Editors) loop
         Write_Editor_Config (Get (Editors, Index));
      end loop;
      for Index in 1 .. Length (Provers) loop
         Write_Prover_Config (Get (Provers, Index));
      end loop;
      Close (File);
   end Write_Why3_Conf_File;

end Gnatprove_Build;
