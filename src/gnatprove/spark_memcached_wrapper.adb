------------------------------------------------------------------------------
--                                                                          --
--                            GNATPROVE COMPONENTS                          --
--                                                                          --
--              S P A R K _ M E M C A C H E D _ W R A P P E R               --
--                                                                          --
--                                 B o d y                                  --
--                                                                          --
--                     Copyright (C) 2017-2026, AdaCore                     --
--                                                                          --
-- gnatprove is  free  software;  you can redistribute it and/or  modify it --
-- under terms of the  GNU General Public License as published  by the Free --
-- Software  Foundation;  either version 3,  or (at your option)  any later --
-- version.  gnatprove is distributed  in the hope that  it will be useful, --
-- but WITHOUT ANY WARRANTY; without even the implied warranty of  MERCHAN- --
-- TABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public --
-- License for  more details.  You should have  received  a copy of the GNU --
-- General Public License  distributed with  gnatprove;  see file COPYING3. --
-- If not,  go to  http://www.gnu.org/licenses  for a complete  copy of the --
-- license.                                                                 --
--                                                                          --
-- gnatprove is maintained by AdaCore (http://www.adacore.com)              --
--                                                                          --
------------------------------------------------------------------------------

with Ada.Command_Line; use Ada.Command_Line;
with Ada.Directories;
with Ada.Exceptions;
with Ada.Streams;
with Ada.Strings.Fixed;
with Ada.Strings.Unbounded;
with Ada.Text_IO.Text_Streams;
with Cache_Client;
with Filecache_Client;
with GNAT.Expect;      use GNAT.Expect;
with GNAT.OS_Lib;      use GNAT.OS_Lib;
with GNAT.Regpat;      use GNAT.Regpat;
with GNAT.Sockets;     use GNAT.Sockets;
with GNATCOLL.Hash.Blake3;
with GNATCOLL.Mmap;
with Memcache_Client;

procedure SPARK_Memcached_Wrapper
with No_Return
is

   subtype Hash_Context is GNATCOLL.Hash.Blake3.Blake3_Context;
   subtype Message_Digest is GNATCOLL.Hash.Blake3.Blake3_Digest;
   --  The above subtypes make the subsequent code independent of the chosen
   --  hash function. In the future we can easily switch to other functions,
   --  as long as their APIs follow the current GNATCOLL.Hash conventions.

   --  Cache prover invocations by hashing the prover command and its input
   --  file. On a hit, replay the previous prover output with a cache marker.

   --  Invocation:
   --  spark_memcached_wrapper salt cache-spec prover <args> filename

   --  The salt is an arbitrary string that is hashed as well, but is not part
   --  of the command name or command line of the tool.

   type Cache_Kind is (File_Cache, Memcached_Cache);

   type Cache_Spec (Kind : Cache_Kind := Memcached_Cache) is record
      case Kind is
         when File_Cache =>
            Directory : Ada.Strings.Unbounded.Unbounded_String;

         when Memcached_Cache =>
            Host : Ada.Strings.Unbounded.Unbounded_String;
            Port : Port_Type;
      end case;
   end record;

   Raw_Output : constant Ada.Text_IO.Text_Streams.Stream_Access :=
     Ada.Text_IO.Text_Streams.Stream (Ada.Text_IO.Standard_Output);
   --  Standard output seen as a stream of bytes. Writing through it goes to
   --  the same buffer as ordinary text output, but suppresses the end-of-line
   --  translation that text output applies on some platforms.
   function Parse_Cache_Spec return Cache_Spec;
   --  @return the parsed and validated cache specification from Argument (2)

   function Init_Client (Spec : Cache_Spec) return Cache_Client.Cache'Class;
   --  @return a connection to the cache described by Spec

   function Cache_Source (Spec : Cache_Spec) return String;
   --  Return either "file" or "memcached" based on Spec

   function Compute_Key return Message_Digest;
   --  @return the key to be used for this invocation of the wrapper in the
   --    memcached table.

   procedure Hash_Commandline (C : in out Hash_Context);
   --  @param C the hash context to be updated
   --  Hash the prover command and arguments. The final argument is the input
   --  file name, whose contents are hashed separately.

   procedure Hash_Binary (C : in out Hash_Context; Execname : String);
   --  If the binary Fn is on the PATH and there is a file Fn.hash next to it,
   --  we read that file and add it to the context.

   procedure Hash_File (C : in out Hash_Context; Fn : String);
   --  @param C the hash context to be updated
   --  @param Fn the file to be hashed
   --  Compute a hash of the file in argument.

   function Filter_Prover_Output (Cmd : String; Output : String) return String;
   --  Return Output with noisy prover statistics removed, to keep cached
   --  prover results small and easy to inspect. Only cvc5 output is filtered;
   --  any other command is returned unchanged. The lines that are kept are
   --  reproduced byte for byte, including their line terminator, so that the
   --  line endings of the tool are preserved.

   function Has_Prover_Answer (Output : String) return Boolean;
   --  Return True if Output contains a line that is a recognized answer of
   --  one of the automatic provers, including the answers that report a
   --  step limit. Output that contains no such line could be a crash, an early
   --  exit due to memory limits, or other cases.  Such output must not be
   --  cached, as it would then be replayed forever, in particular on a
   --  machine or a configuration where the run would have concluded.
   --
   --  This is an allowlist rather than a denylist of failures, as it is
   --  preferable to require a rerun over an incorrect cache entry. The
   --  allowlist is based on the recognized outputs of the supported provers.

   procedure Put_Raw (S : String);
   --  Write S to standard output as is, without appending a line terminator
   --  and without any end-of-line translation. Use this to relay output
   --  captured from another tool, whose line terminators belong to that tool
   --  and must be preserved.

   procedure Put_Raw_Line (S : String);
   --  Write S to standard output followed by a single line feed. Use this for
   --  lines generated by this program, whose line structure is ours to decide.

   procedure Report_Error (Msg : String)
   with No_Return;
   --  @param Msg error message to be reported
   --  Write a wrapper error to standard error and exit with failure

   ------------------
   -- Cache_Source --
   ------------------

   function Cache_Source (Spec : Cache_Spec) return String is
   begin
      return (if Spec.Kind = File_Cache then "file" else "memcached");
   end Cache_Source;

   -----------------
   -- Compute_Key --
   -----------------

   function Compute_Key return Message_Digest is
      C : Hash_Context;
   begin
      C.Init_Hash_Context;

      --  We first hash the salt (first argument of the command line)

      C.Update_Hash_Context (Argument (1));

      --  The file is hashed separately here, it always comes last on the
      --  command line.

      Hash_File (C, Argument (Argument_Count));

      --  Hash the rest of the command line

      Hash_Commandline (C);

      --  Read the binary hash if present

      if Argument_Count >= 3 then
         Hash_Binary (C, Argument (3));
      end if;
      return C.Hash_Digest;
   end Compute_Key;

   --------------------------
   -- Filter_Prover_Output --
   --------------------------

   function Filter_Prover_Output (Cmd : String; Output : String) return String
   is
      use Ada.Strings.Fixed;
      use Ada.Strings.Unbounded;

      function Is_Dropped_Stat_Line (Line : String) return Boolean;
      --  True for a cvc5 statistics line that should be removed, that is a
      --  line of the form "<name> = <value>" whose name is namespaced with
      --  "::", except for the resource::resourceUnitsUsed statistic, which
      --  gnatwhy3 consumes to count proof steps.

      --------------------------
      -- Is_Dropped_Stat_Line --
      --------------------------

      function Is_Dropped_Stat_Line (Line : String) return Boolean is
         Sep : constant Natural := Index (Line, " = ");
      begin
         if Sep = 0 then
            return False;
         end if;
         declare
            Name : String renames Line (Line'First .. Sep - 1);
         begin
            return
              Index (Name, "::") > 0
              and then Name /= "resource::resourceUnitsUsed";
         end;
      end Is_Dropped_Stat_Line;

      Result : Unbounded_String;
      Pos    : Positive := Output'First;

   begin
      --  cvc5 is invoked with --stats-internal because that is the only switch
      --  under which it prints the resource::resourceUnitsUsed statistic that
      --  gnatwhy3 consumes. That switch also dumps many other statistics,
      --  which needlessly bloat and obscure the proof cache. We keep every
      --  line except those extra statistics lines.

      if Cmd /= "cvc5" then
         return Output;
      end if;

      while Pos <= Output'Last loop
         declare
            NL        : constant Natural :=
              Index (Output (Pos .. Output'Last), "" & ASCII.LF);
            Line_Last : constant Natural :=
              (if NL = 0 then Output'Last else NL);
            Line      : String renames Output (Pos .. Line_Last);
            --  Current line, including its trailing line feed if any
         begin
            if not Is_Dropped_Stat_Line (Line) then
               Append (Result, Line);
            end if;
            Pos := Line_Last + 1;
         end;
      end loop;

      return To_String (Result);
   end Filter_Prover_Output;

   -----------------------
   -- Has_Prover_Answer --
   -----------------------

   function Has_Prover_Answer (Output : String) return Boolean is

      Reason_Unknown : constant Pattern_Matcher :=
        Compile ("^\(:reason-unknown [^)]*\)$");
      --  The SMT-LIB reply to a "get-info :reason-unknown" query, emitted by
      --  cvc5, z3 and colibri after an "unknown" answer.

      Alt_Ergo_Answer : constant Pattern_Matcher :=
        Compile
          ("^(; )?File "".*"", line [0-9]+, characters [0-9]+-[0-9]+:"
           & " ?(Valid|Invalid|I don't know)($|[ (])");
      --  The answer line of alt-ergo, which locates the goal it answers about

      Alt_Ergo_Step_Limit : constant Pattern_Matcher :=
        Compile ("^\[Error\]; Fatal Error: Steps limit reached($|: )");

      function Is_Answer_Line (Line : String) return Boolean;
      --  Return True if Line is one of the recognized answers

      --------------------
      -- Is_Answer_Line --
      --------------------

      function Is_Answer_Line (Line : String) return Boolean is
      begin
         return
           Line
           in "unsat"
            | "sat"
            | "unknown"
            | "Fail"
            | "(Step limit reached)"
            | "steplimitreached"
            | "unknown (RESOURCEOUT)"
           or else Match (Reason_Unknown, Line)
           or else Match (Alt_Ergo_Answer, Line)
           or else Match (Alt_Ergo_Step_Limit, Line);
      end Is_Answer_Line;

      Pos : Positive := Output'First;

   begin
      --  Recognizing an answer line accepts the whole output, including
      --  anything the prover printed after that answer.

      while Pos <= Output'Last loop
         declare
            use Ada.Strings.Fixed;

            NL        : constant Natural :=
              Index (Output (Pos .. Output'Last), "" & ASCII.LF);
            Line_Last : constant Natural :=
              (if NL = 0 then Output'Last else NL - 1);

            --  Line terminators may be CRLF, so drop a trailing carriage
            --  return before comparing.

            Last : constant Natural :=
              (if Line_Last >= Pos and then Output (Line_Last) = ASCII.CR
               then Line_Last - 1
               else Line_Last);
         begin
            if Is_Answer_Line (Output (Pos .. Last)) then
               return True;
            end if;
            Pos := Line_Last + 2;
         end;
      end loop;

      return False;
   end Has_Prover_Answer;

   -----------------
   -- Hash_Binary --
   -----------------

   procedure Hash_Binary (C : in out Hash_Context; Execname : String) is

      function Compute_Hash_Filename (Exec : String) return String;
      --  Compute the hashfile name from the executable name by locating the
      --  file in the PATH, then adding ".hash", or replacing the suffix with
      --  ".hash", if any.

      ---------------------------
      -- Compute_Hash_Filename --
      ---------------------------

      function Compute_Hash_Filename (Exec : String) return String is
         Fn : String_Access := GNAT.OS_Lib.Locate_Exec_On_Path (Exec);
      begin
         if Fn = null then
            return "";
         end if;
         declare
            Ext : constant String := Ada.Directories.Extension (Fn.all);
         begin
            return
               Result : constant String :=
                 (if Ext = ""
                  then Fn.all & ".hash"
                  else Fn (Fn'First .. Fn'Last - Ext'Length) & ".hash")
            do
               Free (Fn);
            end return;
         end;
      end Compute_Hash_Filename;

      Hash_Fn : constant String := Compute_Hash_Filename (Execname);
   begin
      if Hash_Fn /= "" and then Ada.Directories.Exists (Hash_Fn) then
         Hash_File (C, Hash_Fn);
      end if;
   end Hash_Binary;

   ----------------------
   -- Hash_Commandline --
   ----------------------

   procedure Hash_Commandline (C : in out Hash_Context) is
   begin
      for I in 3 .. Argument_Count - 1 loop
         C.Update_Hash_Context (Argument (I));
      end loop;
   end Hash_Commandline;

   ---------------
   -- Hash_File --
   ---------------

   procedure Hash_File (C : in out Hash_Context; Fn : String) is
      use GNATCOLL.Mmap;
      File   : Mapped_File;
      Region : Mapped_Region;

   begin
      File := Open_Read (Fn);

      Read (File, Region);

      declare
         S : constant String (1 .. Integer (Length (File)))
         with Import, Address => Data (Region).all'Address;
         --  A fake string directly mapped onto the file contents

      begin
         C.Update_Hash_Context (S);
      end;

      Free (Region);

      Close (File);
   end Hash_File;

   -----------------
   -- Init_Client --
   -----------------

   function Init_Client (Spec : Cache_Spec) return Cache_Client.Cache'Class is
   begin
      case Spec.Kind is
         when File_Cache =>
            return
              Filecache_Client.Init
                (Ada.Strings.Unbounded.To_String (Spec.Directory));

         when Memcached_Cache =>
            return
              Memcache_Client.Init
                (Ada.Strings.Unbounded.To_String (Spec.Host), Spec.Port);
      end case;
   end Init_Client;

   ----------------------
   -- Parse_Cache_Spec --
   ----------------------

   function Parse_Cache_Spec return Cache_Spec is
      Info  : String renames Argument (2);
      Colon : constant Natural := Ada.Strings.Fixed.Index (Info, ":");

      Wrong_Port_Msg : constant String :=
        ("port value should be an integer between 1 and 65535");
      use type Ada.Directories.File_Kind;
   begin
      if Colon = 0 then
         Report_Error
           ("the expected format of option --memcached-server "
            & "is hostname:portnumber, but no colon was found");
      end if;

      if Colon = Info'First then
         Report_Error ("cache specification has an empty cache kind/hostname");
      end if;

      if Colon = Info'Last then
         Report_Error ("cache specification has an empty port or directory");
      end if;

      declare
         First  : String renames Info (Info'First .. Colon - 1);
         Second : String renames Info (Colon + 1 .. Info'Last);
         Port   : Port_Type;
      begin
         if First = "file" then
            if not Ada.Directories.Exists (Second)
              or else
                Ada.Directories.Kind (Second) /= Ada.Directories.Directory
            then
               Report_Error
                 ("file caching: expected an existing directory: " & Second);
            end if;

            return
              (Kind      => File_Cache,
               Directory =>
                 Ada.Strings.Unbounded.To_Unbounded_String (Second));
         else
            begin
               Port := Port_Type'Value (Second);
            exception
               when Constraint_Error =>
                  Report_Error (Wrong_Port_Msg);
            end;

            if Port = No_Port then
               Report_Error (Wrong_Port_Msg);
            end if;

            return
              (Kind => Memcached_Cache,
               Host => Ada.Strings.Unbounded.To_Unbounded_String (First),
               Port => Port);
         end if;
      end;
   end Parse_Cache_Spec;

   -------------
   -- Put_Raw --
   -------------

   procedure Put_Raw (S : String) is
      use Ada.Streams;

      --  View the characters of S as bytes, without copying them

      Bytes : Stream_Element_Array (1 .. S'Length)
      with Import, Address => S'Address;

   begin
      Raw_Output.Write (Bytes);
   end Put_Raw;

   ------------------
   -- Put_Raw_Line --
   ------------------

   procedure Put_Raw_Line (S : String) is
   begin
      Put_Raw (S & ASCII.LF);
   end Put_Raw_Line;

   ------------------
   -- Report_Error --
   ------------------

   procedure Report_Error (Msg : String) is
   begin
      Ada.Text_IO.Put_Line (Ada.Text_IO.Standard_Error, Msg);
      GNAT.OS_Lib.OS_Exit (1);
   end Report_Error;

begin

   --  We need this extra declare block so that the declarations are executed
   --  in the scope of the exception handler below.

   declare
      Spec  : constant Cache_Spec := Parse_Cache_Spec;
      Cache : Cache_Client.Cache'Class := Init_Client (Spec);

      Key    : constant String := Compute_Key;
      Msg    : constant String := Cache.Get (Key);
      Status : aliased Integer := 0;
   begin
      if Msg'Length /= 0 then
         Put_Raw (Msg);

         --  Start the cache marker on a fresh line even when the prover output
         --  has no trailing line terminator.

         if Msg (Msg'Last) /= ASCII.LF then
            Put_Raw ("" & ASCII.LF);
         end if;

         Put_Raw_Line ("spark_memcached_wrapper: " & Cache_Source (Spec));
      else
         declare
            Arguments : Argument_List (1 .. Argument_Count - 3);
         begin
            for I in Arguments'Range loop
               Arguments (I) := new String'(Argument (I + 3));
            end loop;
            declare
               Cmd : String renames Argument (3);

               Raw : constant String :=
                 Get_Command_Output
                   (Cmd, Arguments, "", Status'Access, Err_To_Out => True);

               --  Filter the output before both caching and forwarding it, so
               --  that a cache hit replays exactly what a cache miss produces.

               Msg : constant String := Filter_Prover_Output (Cmd, Raw);
            begin
               --  Relay the output before touching the cache, so that a
               --  failure of the cache degrades to "not cached" rather than
               --  to losing the output of the tool.

               Put_Raw (Msg);

               --  Some provers encode their answer in the exit status.
               --  Cache runs whose output contains a recognized answer.

               if Has_Prover_Answer (Msg) then
                  begin
                     Cache.Set (Key, Msg);
                  exception
                     when others =>
                        null;
                  end;
               end if;
            end;
         end;
      end if;
      Cache.Close;
      GNAT.OS_Lib.OS_Exit (Status);
   end;
exception
   when Error : GNAT.Sockets.Socket_Error | GNAT.Sockets.Host_Error =>
      Report_Error (Ada.Exceptions.Exception_Message (Error));
end SPARK_Memcached_Wrapper;
