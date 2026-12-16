------------------------------------------------------------------------------
--                                                                          --
--                            GNAT2WHY COMPONENTS                           --
--                                                                          --
--                        G N A T 2 W H Y - U T I L S                       --
--                                                                          --
--                                 S p e c                                  --
--                                                                          --
--                     Copyright (C) 2010-2026, AdaCore                     --
--                                                                          --
-- gnat2why is  free  software;  you can redistribute  it and/or  modify it --
-- under terms of the  GNU General Public License as published  by the Free --
-- Software  Foundation;  either version 3,  or (at your option)  any later --
-- version.  gnat2why is distributed  in the hope that  it will be  useful, --
-- but WITHOUT ANY WARRANTY; without even the implied warranty of  MERCHAN- --
-- TABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public --
-- License for  more details.  You should have  received  a copy of the GNU --
-- General  Public License  distributed with  gnat2why;  see file COPYING3. --
-- If not,  go to  http://www.gnu.org/licenses  for a complete  copy of the --
-- license.                                                                 --
--                                                                          --
-- gnat2why is maintained by AdaCore (http://www.adacore.com)               --
--                                                                          --
------------------------------------------------------------------------------

with Ada.Containers.Hashed_Maps;
with Ada.Containers.Indefinite_Doubly_Linked_Lists;
with Ada.Containers.Indefinite_Vectors;
with Checked_Types;        use Checked_Types;
with Common_Containers;    use Common_Containers;
with Gnat2Why.Tables;      use Gnat2Why.Tables;
with Namet;                use Namet;
with Snames;               use Snames;
with SPARK_Atree;          use SPARK_Atree;
with SPARK_Atree.Entities; use SPARK_Atree.Entities;
with SPARK_Definition;
with SPARK_Definition.Annotate;
with SPARK_Util;           use SPARK_Util;
with SPARK_Util.Types;     use SPARK_Util.Types;
with Types;                use Types;
with Uintp;                use Uintp;
with VC_Kinds;             use VC_Kinds;
with Why.Atree;            use Why.Atree;
with Why.Atree.Accessors;  use Why.Atree.Accessors;
with Why.Gen.Binders;      use Why.Gen.Binders;
with Why.Ids;              use Why.Ids;
with Why.Sinfo;            use Why.Sinfo;
with Why.Types;            use Why.Types;

package Gnat2Why.Util is

   package Ada_Ent_To_Why is

      --  This package maps Ada names to Why.Gen.Binders.Item_Type values.
      --  Keys are Entity_Ids or Entity_Names, the latter also allowing opaque
      --  globals without an Ada entity. Scopes allow temporary mappings.

      type Map is private;
      type Cursor is private;

      Empty_Map  : constant Map;
      No_Element : constant Cursor;

      procedure Insert (M : in out Map; E : Entity_Id; W : Item_Type);

      procedure Insert (M : in out Map; E : Entity_Name; W : Item_Type);

      function Element (M : Map; E : Entity_Id) return Item_Type;
      function Element (C : Cursor) return Item_Type;

      function Find (M : Map; E : Entity_Id) return Cursor;
      function Find (M : Map; E : Entity_Name) return Cursor;

      function Has_Element (M : Map; E : Entity_Id) return Boolean;
      function Has_Element (C : Cursor) return Boolean;

      procedure Push_Scope (M : in out Map);
      --  Mark that a new scope has begun. See the documentation of
      --  [Pop_Scope].

      procedure Pop_Scope (M : in out Map);
      --  Restore the map into the state it was at the last call to Push_Scope.
      --  Does nothing if Push_Scope was never called.

   private

      --  The implementation is a simple map from Ada entities to Items. In
      --  fact we need two maps, because some of the keys are not Entity_Ids,
      --  but Entity_Names.

      --  To implement scopes, for all modifications to the maps, we register
      --  the inverse action into a stack, which is replayed in reverse order
      --  on "pop". This is called the undo stack.

      --  To support several nested scopes, instead of having a nested data
      --  structure, we insert "boundary" actions in the undo stack, which
      --  stop the undoing at that point.

      package Name_To_Why_Map is new
        Ada.Containers.Hashed_Maps
          (Key_Type        => Entity_Name,
           Element_Type    => Item_Type,
           Hash            => Name_Hash,
           Equivalent_Keys => "=",
           "="             => "=");

      package Ent_To_Why is new
        Ada.Containers.Hashed_Maps
          (Key_Type        => Node_Id,
           Element_Type    => Item_Type,
           Hash            => Node_Hash,
           Equivalent_Keys => "=",
           "="             => "=");

      type Action_Enum is
        (Insert_Ent, Insert_Name, Remove_Ent, Remove_Name, Boundary);

      type Action (Kind : Action_Enum) is record
         case Kind is
            when Boundary =>
               null;

            when Remove_Ent =>
               Rem_Entity : Entity_Id;

            when Remove_Name =>
               Rem_Name : Entity_Name;

            when Insert_Ent | Insert_Name =>
               Ins_Binder : Item_Type;
               case Kind is
                  when Insert_Ent =>
                     Ins_Entity : Entity_Id;

                  when Insert_Name =>
                     Ins_Name : Entity_Name;

                  when others =>
                     null;
               end case;
         end case;
      end record;

      package Undo_Stacks is new
        Ada.Containers.Indefinite_Doubly_Linked_Lists
          (Element_Type => Action,
           "="          => "=");

      type Map is record
         Entity_Ids   : Ent_To_Why.Map;
         Entity_Names : Name_To_Why_Map.Map;
         Undo_Stack   : Undo_Stacks.List;
      end record;

      Empty_Map : constant Map :=
        Map'
          (Entity_Ids   => Ent_To_Why.Empty_Map,
           Entity_Names => Name_To_Why_Map.Empty_Map,
           Undo_Stack   => Undo_Stacks.Empty_List);

      type Cursor_Kind is (CK_Ent, CK_Str);

      type Cursor is record

         --  This should be a variant record, but then it could not be a
         --  completion of the private type above, so here we have the
         --  invariant that when Kind = CK_Ent, then Ent_Cursor is valid,
         --  otherwise, Name_Cursor is valid.

         Kind        : Cursor_Kind;
         Ent_Cursor  : Ent_To_Why.Cursor;
         Name_Cursor : Name_To_Why_Map.Cursor;
      end record;

      No_Element : constant Cursor :=
        Cursor'
          (Kind        => CK_Ent,
           Ent_Cursor  => Ent_To_Why.No_Element,
           Name_Cursor => Name_To_Why_Map.No_Element);

   end Ada_Ent_To_Why;

   package Ada_Node_To_Why_Id is new
     Ada.Containers.Hashed_Maps
       (Key_Type        => Node_Id,
        Equivalent_Keys => "=",
        Hash            => Node_Hash,
        Element_Type    => W_Identifier_Id);

   Symbol_Table : Ada_Ent_To_Why.Map := Ada_Ent_To_Why.Empty_Map;
   --  Current entity-to-item mappings, including local replacements such as
   --  formal parameters in a generated function. Enclose temporary mappings
   --  in Push_Scope/Pop_Scope to restore the surrounding mappings afterwards.

   Continuation_Stack : Continuation_Vectors.Vector;
   --  Stack of all the continuation messages relevant for the translation of
   --  the current expression.

   --  This package defines the tree structure which is used to aggregate
   --  the associations inside deep delta aggregates and Modifies aspects. The
   --  structure is used as a pattern for the structure of the base expression.
   --  It is extended on demands depending on the (record) subcomponents which
   --  are effectively mentioned in selectors. For array components, as the
   --  index values might not be statically known, a single branch is
   --  created.

   generic
      type Value_Type is private;
      --  Value stored in written leaves only

      with procedure Free (X : in out Value_Type) is null;
      --  Reclamation procedure for values
      with
        function Record_Access
          (Prefix : Value_Type; Field : Entity_Id) return Value_Type;
      with
        function Array_Access
          (Prefix : Value_Type; Index : Positive) return Value_Type;
      with
        function Designated_Data_Access
          (Prefix : Value_Type) return Value_Type;
      --  Mutators that deduce the value of components from the value of the
      --  prefix. They are used when expanding the pattern.

      In_Delta : Boolean;
      --  True if accesses are coming from deep delta aggregates. They are
      --  not formated in the same way as regular accesses, as the root is
      --  missing.

   package Association_Trees
   is
      --  The component associations are inserted in the tree in the following
      --  manner. Each node in the tree contains a sequence of "constrained
      --  values", one per association, always in the same order.
      --  These constrained values contain an array of "choices", which are
      --  basically concrete values for the array indexes that occur in the
      --  prefix of the selector, the association data, and a status. The
      --  status can be "preserved", "partial", if the association updates a
      --  subcomponent of the prefix, or "entire" with an associated value. The
      --  last case corresponds to a write. If the tree has several branches
      --  after a write - e.g. .F is written with the value V, but the tree
      --  mentions .F.G - then the write is propagated to the subtree - .F.G is
      --  entirely written with the value Record_Access (V, G).
      --
      --  As an example, consider the following deep delta aggregate:
      --
      --    (... with delta F (I).G => V,
      --                    H => W,
      --                    F (J).G.E => X)
      --
      --  Here are the association stored in its update tree:
      --
      --  Values => ([], PARTIAL), ([], PARTIAL), ([], PARTIAL)
      --  Fields =>
      --     F =>
      --        Values  => ([], PARTIAL), ([], PRESERVED), ([], PARTIAL)
      --        Content =>
      --            Values => ([I], PARTIAL), ([.], PRESERVED), ([J], PARTIAL)
      --            Fields =>
      --               G =>
      --                  Values => ([I], ENTIRE: V), .., ([J], PARTIAL)
      --                  Fields =>
      --                     E =>
      --                       Values => ([I], ENTIRE: V.E), ..,
      --                                  ([J], ENTIRE: X)
      --     H =>
      --        Values => ([], PRESERVED), ([], ENTIRE: W), ([], PRESERVED)

      type Write_Kind is (Preserved, Partial, Entire);

      type Write_Type (Kind : Write_Kind := Preserved) is record
         case Kind is
            when Entire =>
               Value : Value_Type;

            when others =>
               null;
         end case;
      end record;
      --  Writes are used for the status of constrained values. They can either
      --  be the special values Preserved and Partial, or Entire with a value
      --  given as a path.

      subtype Array_Dim is Pos range 1 .. 4;
      type Indices_Type is array (Array_Dim range <>) of Node_Id;

      type Array_Indices (Dim : Array_Dim := 1) is record
         Indices : Indices_Type (1 .. Dim);
      end record;

      type Choice_Array is array (Positive range <>) of Array_Indices;

      type Constrained_Value (Size : Natural) is record
         Ada_Node : Node_Id;
         Guard    : Opt_N_Subexpr_Id;
         Status   : Write_Type;
         Choices  : Choice_Array (1 .. Size);
      end record;
      --  Constrained values contain a sequence of choices giving concrete
      --  values as Ada nodes (if any, Empty otherwise) for the indexes in the
      --  prefix and a status to represent the write. They contain also an
      --  Ada_Node which can be used to locate checks on writes (either record
      --  or array accesses or predicate checks or leak checks) as well as
      --  association data.

      package Constrained_Value_Vectors is new
        Ada.Containers.Indefinite_Vectors (Positive, Constrained_Value);

      type Tree_Kind is
        (Entire_Object, Record_Components, Array_Components, Designated_Data);

      type Write_Status;
      type Write_Status_Access is access Write_Status;

      package Write_Status_Maps is new
        Ada.Containers.Hashed_Maps
          (Key_Type        => Node_Id,
           Element_Type    => Write_Status_Access,
           Hash            => Common_Containers.Node_Hash,
           Equivalent_Keys => "=");

      type Write_Status (Kind : Tree_Kind) is limited record
         Ty     : Entity_Id;
         Values : Constrained_Value_Vectors.Vector;
         case Kind is
            when Entire_Object =>
               null;

            when Record_Components =>
               Component_Status : Write_Status_Maps.Map;

            when Array_Components =>
               Content_Status : Write_Status_Access;

            when Designated_Data =>
               Designated_Status : Write_Status_Access;
         end case;
      end record;
      --  The tree represents the structure of the base expression in the delta
      --  aggregate or Modifies aspect element. It is extended (or unfolded) on
      --  demand so that subtrees correspond to subcomponents which are
      --  mentioned in the construct.
      --  A tree or subtree can be either a leaf of kind Entire_Object (for
      --  subcomponents which are either not composite or still folded), a
      --  (partially) unfolded record, containing a subtree for each component
      --  mentioned in the aggregate, an unfolded array containing a subtree
      --  for all its components grouped together, or an unfolded access
      --  containing a subtree for its designated value..
      --  Each node of the tree contains a sequence of constrained values, one
      --  per association in the aggregate or aspect. The choices in the
      --  constrained values give only the index values in the prefix, so the
      --  values of the Content_Status subtree of an unfolded array write
      --  status will contain an additional choice compared to the values of
      --  the array. The choice will be empty for preserved and propagated
      --  values (all indexes are preserved/updated).

      ------------------------------------
      -- Handling of Write_Status Trees --
      ------------------------------------

      procedure Create (Ty : Entity_Id; Writes : out Write_Status_Access)
      with Post => Writes /= null;
      --  Allocate a write status for the composite type Ty

      procedure Finalize (Writes : in out Write_Status_Access)
      with Pre => Writes /= null;
      --  Deallocate a write status

      procedure Insert_Association
        (Writes      : in out not null Write_Status_Access;
         Deep_Access : Node_Id;
         Value       : Value_Type;
         Guard       : Opt_N_Subexpr_Id := Empty);
      --  Insert a new association Deep_Access => Value in Writes

      procedure Print_Writes (Writes : Write_Status);
      pragma Unreferenced (Print_Writes);
      --  For debugging purposes

      -----------------------------------------------------
      -- Shared Functionalities for Predicate Generation --
      -----------------------------------------------------

      function Transform_Choice
        (Choice    : Node_Id;
         Index     : W_Identifier_Id;
         Value_Map : Ada_Node_To_Why_Id.Map) return W_Pred_Id;
      --  Generates Index = Choice using the mappings in Value_Map to get the
      --  Temporary identifier which should be used for Choice.

      function Transform_Choices
        (Choices   : Choice_Array;
         Indices   : W_Identifier_Array;
         Value_Map : Ada_Node_To_Why_Id.Map) return W_Pred_Id;
      --  Generate Indices (I) = Choices (J).Indices (K) /\ ...
      --  taking the choices and indices in the order in which they appear.

   end Association_Trees;

   package W_Pred_Vectors is
      type Vector is limited private;
      --  Ad-hoc type for a vector of predicate ids that can be used to create
      --  conjunctions (or disjunctions) without knowing the number of
      --  conjuncts beforehand.

      procedure Append (V : in out Vector; Pred : W_Pred_Id);
      --  Append a predicate to the vector

      function To_Array (V : in out Vector) return W_Pred_Array
      with Post => Is_Empty (V);
      --  Get the content of the vector as an array. Clear the vector.

      function Is_Empty (V : Vector) return Boolean;
      --  Return true if V has no elements

   private
      type W_Pred_Array_Acc is access W_Pred_Array;

      type Vector is record
         Content : W_Pred_Array_Acc;
         Top     : Natural := 0;
      end record
      with
        Predicate =>
          Top = 0 or else (Content /= null and then Top in Content'Range);

      function Is_Empty (V : Vector) return Boolean
      is (V.Top = 0);
   end W_Pred_Vectors;

   function Term_Domain (Domain : EW_Domain) return EW_Domain
   is (case Domain is
         when EW_Pred | EW_Term  => EW_Term,
         when EW_Prog | EW_Pterm => EW_Pterm);
   --  @return the term domain corresponding to the [Domain] parameter

   function Prog_Or_Term_Domain (Domain : EW_Domain) return EW_Domain
   is (case Domain is
         when EW_Pred => EW_Term,
         when others  => Domain);
   --  @return the program or term domain corresponding to the [Domain]
   --     parameter, which means essentially converting predicate to term.

   type W_Section_Id is (WF_Context, WF_Main);
   --  WF_Context is used for all theories except the ones that contain VCs
   --  WF_Main is used for all theories that contain VCs

   type Old_Policy_Kind is (Ignore, As_Old, Use_Map, Raise_Error);
   --  Kind for policy with respect to encoding of 'Old attribute:
   --  Ignore if Old should be ignored, As_Old to use the 'old' keyword of
   --  Why3, Use_Map to use the map for old, and Raise_Error to raise
   --  Program_Error.

   type GM_Kind is (GM_None, GM_Label, GM_Toplevel);
   --  Used to indicate whether we should generate pretty-printing labels. The
   --  meaning of the flags is as follows:
   --    GM_None     - don't generate pretty-printing labels
   --    GM_Label    - do generate pretty-printing labels
   --    GM_Toplevel - do generate pretty-printing labels for subterms, but not
   --                  for this node

   type Transformation_Params is record
      Overflow_Mode : Overflow_Mode_Kind;
      --  Select the general or assertion overflow mode from the configuration
      Gen_Marker    : GM_Kind;
      --  Flag that indicates whether the transformation should include in the
      --  generated Why3 node a special label, to be used to show which part of
      --  a possibly large assertion is not proved.
      Ref_Allowed   : Boolean;
      --  Flag that is True if references are allowed
      Old_Policy    : Old_Policy_Kind;
      --  Policy for encoding of 'Old attribute
      Warn_On_Dead  : Boolean;
      --  Flag that is False if warnings on dead code and branches are
      --  disabled, including translations which do not generate checks.
   end record;
   --  Independent policies for translating Ada expressions to Why3

   subtype Why_Section is Why_Node_Lists.List;

   type Theory_UC is record
      Th       : W_Theory_Declaration_Id;
      Module   : W_Module_Id;
      Section  : W_Section_Id;
      Finished : Boolean;
   end record;
   --  Used to construct a new theory by adding declarations one by one to it.
   --  Adding is only allowed if "Finished" is False.

   Empty_Theory : constant Theory_UC :=
     (Th       => Why_Empty,
      Module   => Why_Empty,
      Section  => WF_Context,
      Finished => False);

   procedure Init_Why_Sections;
   --  Call this procedure to initialize the predefined sections of the Why
   --  file.

   Why_Sections : array (W_Section_Id) of Why_Section;

   Why_File_Suffix : constant String := ".mlw";

   ------------------------------------
   -- Usual transformation parameters --
   ------------------------------------

   function Body_Params return Transformation_Params
   is (Transformation_Params'
         (Overflow_Mode => General_Overflow,
          Gen_Marker    => GM_None,
          Ref_Allowed   => True,
          Old_Policy    => Use_Map,
          Warn_On_Dead  => True));
   --  Generate checks in ordinary executable expressions

   function Contract_VC_Params return Transformation_Params
   is (Body_Params with delta Overflow_Mode => Assertion_Overflow);
   --  Generate checks in assertion expressions

   function Contract_Body_Params return Transformation_Params
   is (Body_Params with delta Warn_On_Dead => False);
   --  Generate the contract to prove for a subprogram body

   function Logic_Params return Transformation_Params
   is (Contract_Body_Params
       with delta Ref_Allowed => False, Old_Policy => As_Old);
   --  Generate logical definitions without mutable references

   --------------
   -- Builders --
   --------------

   function Get_Counterexample_Labels
     (E : Entity_Id; Append_To_Name : String := "") return Symbol_Sets.Set;
   --  Get labels needed for getting counterexample value for entity E.
   --  Note that if the entity does not come from source, return empty set of
   --  labels - these entitities should not be displayed in counterexample.
   --  @param E the entity for that the counterexample value should be get
   --  @param Append_To_Name the string that will be appended to the name of
   --    the corresponding counterexample element

   function Get_Model_Trace_Label
     (E : Entity_Id; Is_Record_Field : Boolean := False; Append : String := "")
      return Symbol_Sets.Set;
   --  Gets model trace label for given entity.
   --  Note that if the entity is empty or does not come from source code,
   --  return the label "model_trace:".
   --  @param E the entity for that get the trace label
   --  @param Is_Record true if the entity is record field
   --  @param Append the string that will be appended to the name of the
   --    counterexample element

   function Get_Model_Trace_Label (Name : String) return Symbol_Sets.Set;
   --  Gets model trace label for given name. This is used for attributes.
   --  For variables and components, use the variant above.

   function Compute_Spec
     (Params : Transformation_Params;
      Nodes  : Node_Lists.List;
      Domain : EW_Domain) return W_Expr_Id;
   --  Compute a proposition from a (possibly empty) list of conjuncts. Returns
   --  True for the empty list.

   function Compute_Spec
     (Params : Transformation_Params;
      E      : Callable_Kind_Id;
      Kind   : Pragma_Id;
      Domain : EW_Domain) return W_Expr_Id
   with
     Pre =>
       Kind
       in Pragma_Precondition | Pragma_Postcondition | Pragma_Refined_Post;
   --  Compute the precondition or postcondition of the generated Why function.
   --  Kind specifies which one is computed.

   function Create_Zero_Binding
     (Vars : Why_Node_Lists.List; Prog : W_Prog_Id) return W_Prog_Id;
   --  Return a program which binds every variable in Vars to 0 in Prog

   function Get_LSP_Contract
     (Params : Transformation_Params; E : Callable_Kind_Id; Kind : Pragma_Id)
      return W_Pred_Id
   with
     Pre =>
       Kind
       in Pragma_Precondition | Pragma_Postcondition | Pragma_Refined_Post;
   --  Returns the precondition or postcondition (depending on Kind) for a
   --  dispatching call.

   function Get_Dispatching_Call_Contract
     (Params : Transformation_Params;
      E      : Callable_Kind_Id;
      Kind   : Pragma_Id;
      Domain : EW_Domain) return W_Expr_Id
   with Pre => Kind in Pragma_Precondition | Pragma_Postcondition;

   function Get_Dispatching_Call_Contract
     (Params : Transformation_Params; E : Callable_Kind_Id; Kind : Pragma_Id)
      return W_Pred_Id
   with Pre => Kind in Pragma_Precondition | Pragma_Postcondition;
   --  Returns the precondition or postcondition (depending on Kind) for a
   --  dispatching call.

   function Get_Static_Call_Contract
     (Params : Transformation_Params; E : Callable_Kind_Id; Kind : Pragma_Id)
      return W_Pred_Id
   with
     Pre =>
       Kind
       in Pragma_Precondition | Pragma_Postcondition | Pragma_Refined_Post;
   --  Returns the precondition or postcondition (depending on Kind) for a
   --  static call.

   function Get_Referenced_Variables
     (Why_Expr : W_Prog_Id; Scope : Entity_Id) return Node_Sets.Set;
   --  Return the set of variables used in Why_Expr and not declared in Scope.
   --  Also include constants of an access-to-variable type and constants with
   --  variable inputs. This is used as a workaround when no flow analysis
   --  routine can be called.

   function New_Check_Info
     (Range_Check_Ty : Opt_Type_Kind_Id := Empty;
      Divisor        : Node_Or_Entity_Id := Empty;
      User_Message   : String_Id := No_String;
      Subject        : String := "";
      Details        : String := "") return Check_Info_Type;
   --  Construct a check info with the supplied information for the fix
   --  message and the current continuation stack.

   -------------
   -- Queries --
   -------------

   function Is_Record_Type_In_Why (E : Entity_Id) return Boolean
   is (Is_Type (E)
       and then
         Retysp_Kind (E)
         in Record_Kind | Incomplete_Or_Private_Kind | Concurrent_Kind);

   function Count_Why_Regular_Fields (E : Type_Kind_Id) return Natural
   with Pre => Is_Record_Type_In_Why (E);
   --  @param E record type or private type whose most underlying type is
   --     a record type. E should be a "Representative Type in SPARK".
   --  @return the number of regular fields in the record representing E into
   --     Why3, which contains:
   --     - One field per component of E visible in SPARK
   --       (use Component_Is_Visible_In_SPARK)
   --     - One field for the private part of E if E is a private type
   --     - One field for the extensions of E if E is tagged
   --     - One field for the private components of E's private ancestors if E
   --       is tagged and has private ancestors (use
   --       Has_Private_Ancestor_Or_Root)
   --     - One field for each part_of variable, if E is a protected type

   function Count_Why_Top_Level_Fields
     (E : Type_Kind_Id; Relaxed_Init : Boolean := False) return Natural
   with Pre => Is_Record_Type_In_Why (E);
   --  @param E record type or private type whose most underlying type is
   --     a record type. E should be a "Representative Type in SPARK".
   --  @return the number of top-level fields in the record representing E into
   --     Why3, which contains:
   --     - A field __split_discrs for discriminants if E has at least one
   --     - A field __split_fields for regular fields if E has at least one
   --       (use Count_Why_Regular_Fields)
   --     - A field __tag if E is tagged
   --     - A field __init_attr for the init wrapper of types with mutable
   --       discriminants.

   function Is_Simple_Private_Type (E : Type_Kind_Id) return Boolean
   with
     Post =>
       Is_Simple_Private_Type'Result
       = (Has_Incomplete_Or_Private_Type (E)
          and then Count_Why_Top_Level_Fields (Retysp (E)) = 1
          and then Count_Why_Regular_Fields (Retysp (E)) = 1
          and then Is_Type (Get_Component_Set (E).First_Element));
   --  @param E type.
   --  @return True if E is a private type with only a single private field.

   function Count_Discriminants (E : Type_Kind_Id) return Natural
   with Post => (Count_Discriminants'Result > 0) = Has_Discriminants (E);
   --  @param E type.
   --  @return the number of discriminants visible in the Retysp of E
   --  In the translation to Why, use Count_Discriminants instead of
   --  Has_Discriminant to avoid counting hidden discriminants.

   function Might_Need_Discriminant_Check (Field : Entity_Id) return Boolean;
   --  Field is a record field, discriminant, private type, or part_of
   --  variable. Return True if a discriminant check might be needed when
   --  accessing Field.

   function Get_Expr_Quantified_Over
     (N : Node_Id; Over_Range : Boolean) return Node_Id;
   --  @return the expression over which quantification is performed

   function Get_Quantified_Variable
     (N : Node_Id; Over_Range : Boolean) return Entity_Id;
   --  @return the entity representing the quantified variable of the
   --     quantification.

   function Is_Initialized_At_Decl (Obj : Object_Kind_Id) return Boolean
   with Pre => Is_Mutable_In_Why (Obj);
   --  Returns True if Obj is always initialized at declaration

   function Is_Initialized_In_Scope
     (Obj : Entity_Id; Scope : Unit_Kind_Id) return Boolean
   with
     Pre =>
       not Is_Declared_In_Unit (Obj, Scope) and then Is_Mutable_In_Why (Obj);
   --  Returns True if Obj is always initialized in the scope of Scope
   --  @param Obj the entity of an object global to Scope which is variable in
   --         why.
   --  @param Scope the entity of a package, entry, task, or subprogram.

   function Is_Mutable_In_Why (E : Entity_Id) return Boolean
   with
     Pre =>
       Ekind (E)
       in E_Constant
        | E_Component
        | E_Discriminant
        | E_Loop_Parameter
        | E_Protected_Type
        | E_Task_Type
        | E_Variable
        | Formal_Kind;
   --  Returns True iff object E is mutable in the Why translation; E must
   --  denote a discriminant or component, an entire object or a concurrent
   --  type (which acts as an implicit formal parameter for protected
   --  operations and possibly as a global for subprograms nested in
   --  protected operations and tasks).

   function Is_Never_Executed_Ghost
     (N : Node_Id; Unit : Entity_Id) return Boolean;
   --  Return True iff node N within unit Unit is in never executed ghost code.
   --  That is, either N is part of a statement marked Ghost with a level
   --  dependent on Static, or the unit itself is marked Ghost with such a
   --  level.

   function Is_Private_Intrinsic_Op (N : N_Op_Id) return Boolean;
   --  @return True iff N is an intrinsic operator on private types. Intrinsic
   --    operators are not translated as operators in Why but as function calls
   --    whenever GNATprove does not see the fullview of its operands.

   function Needs_DIC_Check_At_Decl (Ty : Type_Kind_Id) return Boolean
   with Pre => Has_DIC (Ty);
   --  @param Ty type entity with a DIC
   --  @return True if Ty is the first in its hierarchy to define a non empty
   --     DIC, if its full view is in SPARK, and if its DIC mentions the
   --     current type instance.

   function Needs_DIC_Check_At_Use (Ty : Type_Kind_Id) return Boolean
   with Pre => Has_DIC (Ty);
   --  @param Ty type entity with a DIC
   --  @return True if Ty has a non empty DIC which does not mention the
   --     current type instance.

   function Type_Needs_Dynamic_Invariant
     (T : Type_Kind_Id; Include_Static : Boolean := True) return Boolean;
   --  @param T type entity
   --  @param Include_Static set to False if invariants coming from the
   --     statically known structure of T should be ignored. This is used to
   --     decide whether the dynamic invariant shall be used as a strong
   --     invariant for abstract views of incomplete types (see
   --     Type_Has_Static_Constraints). Such "static" invariants shall not
   --     depend on variables, and shall be safe to assume everywhere (in
   --     particular, the type shall remain inhabited).
   --  @return True if T has a non-trivially True dynamic invariant

   function Type_Has_Static_Constraints (E : Type_Kind_Id) return Boolean;
   --  Return True if E has an entirely static dynamic invariant. This is used
   --  to decide whether the dynamic invariant shall be used as a strong
   --  invariant (part of the Why3 type) for abstract views of incomplete
   --  types instead of a weak invariant (assumed selectively with as part of
   --  the dynamic invariant of the type).

   function Type_Is_Modeled_As_Base (T : Type_Kind_Id) return Boolean;
   --  Returns True if T is a scalar type that should be translated into Why
   --  as a renaming of its base type. This is currently done for dynamic
   --  discrete types and discrete types with empty ranges to avoid having
   --  types with no valid values.

   function Get_Base_Of_Type (T : Type_Kind_Id) return Type_Kind_Id
   with Post => not Type_Is_Modeled_As_Base (Get_Base_Of_Type'Result);
   --  Returns the first type in the ancestors of T which is not modeled as
   --  base. It is the type which we be used to model a type modeled as base.

   function Is_Range_Type_In_Why (T : Type_Kind_Id) return Boolean;
   --  Returns True if T is a scalar type that should be translated into Why
   --  as a range type. This is currently done for static signed integer types.

   function Is_Bitvector_Type_In_Why (T : Type_Kind_Id) return Boolean
   is (Has_Modular_Operations (T)
       and then
         not SPARK_Definition.Annotate.Has_No_Bitwise_Operations_Annotation
               (T));
   --  Return True if T is an integer type that should be translated into why
   --  as a bitvector type.

   function Has_Init_Wrapper (Typ : Type_Kind_Id) return Boolean
   is (SPARK_Definition.Has_Relaxed_Init (Typ)
       or else Might_Contain_Relaxed_Init (Typ));

   function Use_Guard_For_Function (E : Function_Kind_Id) return Boolean;
   --  Decide wether we need a guard for the axiom specifying the contract of
   --  a function E.

   function Use_Split_Form_For_Type (E : Type_Kind_Id) return Boolean;
   --  Decide whether we should use a split form for expressions of a given
   --  type.
   --  This function should be used on entities denoting a type

   function Get_Container_In_Iterator_Specification
     (N : Node_Id) return Node_Id;

   procedure Get_Borrows_From_Decls
     (Decls : List_Id; Borrows : in out Node_Lists.List);
   --  From a list of declarations, returns a list of borrowers, in reverse
   --  order of the declarations.

   procedure Collect_Attr_Parts
     (N : Node_Id; Attr_Id : Attribute_Id; Parts : in out Node_Sets.Set)
   with Pre => Attr_Id in Attribute_Old | Attribute_Loop_Entry;
   --  Add to Parts the prefixes of each reference to the Attr_Id attribute in
   --  N. This is only used for the 'Old and 'Loop_Entry attributes.

   procedure Collect_Attr_Parts
     (L       : Node_Lists.List;
      Attr_Id : Attribute_Id;
      Parts   : in out Node_Sets.Set);
   --  Call Collect_Attr_Parts on all elements of L for attribute Attr_Id

   procedure Collect_Old_Parts (N : Node_Id; Parts : in out Node_Sets.Set);
   --  Call Collect_Attr_Parts for 'Old attribute

   procedure Collect_Old_Parts
     (L : Node_Lists.List; Parts : in out Node_Sets.Set);
   --  Call Collect_Attr_Parts on all elements of L for attribute 'Old

   function Discrete_Choice_Is_Range (Choice : Node_Id) return Boolean;
   --  Return whether Choice is a range ("others" counts as a range)

   ------------------------------
   -- Symbol table subprograms --
   ------------------------------

   procedure Insert_Tmp_Item_For_Entity
     (E : Entity_Id; Name : W_Identifier_Id; Mutable : Boolean := False);

   procedure Insert_Item (E : Entity_Id; I : Item_Type);

   function Why_Type_Of_Entity (E : Entity_Id) return W_Type_Id;
   --  For an object entity in Ada, return the Why type that has been
   --  registered for it in the symbol table.

   function Has_Builtin_Why_Type (E : Object_Kind_Id) return Boolean
   is (Get_Type_Kind (Why_Type_Of_Entity (E)) in EW_Builtin | EW_Split)
   with Pre => Has_Scalar_Type (Etype (E));
   --  For a variable or constant decide whether it has a builtin type in Why3.
   --  Must be called after E has been registered in the symbol table (see
   --  [Insert_Tmp_Item_For_Entity] and [Insert_Item]).
   --  @param E variable or constant of scalar type
   --  @return True iff E has a builtin type in Why3

   function Why_Type_Is_BitVector (Typ : W_Type_Id) return Boolean;
   --  Return wether Typ is a bitvector type.

   function Why_Type_Is_Fixed (Typ : W_Type_Id) return Boolean;
   --  Return wether Typ is a fixed point type.

   function Why_Type_Is_Float (Typ : W_Type_Id) return Boolean;
   --  Return wether Typ is a Float type.

   function BitVector_Type_Size (Typ : W_Type_Id) return Uint;
   --  Return the size in bit of bitvector type Typ.
   --  raise an exception if Typ is not a bitvector type

   procedure Add_To_Graph
     (Map : in out Why_Node_Graphs.Map; From, To : Why_Node_Id);
   --  Add the relation From -> To in the given graph
   --  @param Map a graph
   --  @param From the node from which the relation starts
   --  @param To the node to which the relation goes

   function Get_Graph_Closure
     (Map    : Why_Node_Graphs.Map;
      From   : Why_Node_Sets.Set;
      Filter : Why_Node_Sets.Set := Why_Node_Sets.Empty;
      Mask   : Why_Node_Maps.Map := Why_Node_Maps.Empty)
      return Why_Node_Sets.Set
   with
     Post =>
       Why_Node_Sets.Is_Subset
         (Subset => From, Of_Set => Get_Graph_Closure'Result)
       and then
         Why_Node_Sets.Is_Empty
           (Why_Node_Sets.Intersection (Get_Graph_Closure'Result, Filter));
   --  @param Map the graph
   --  @param From the set of nodes to start from
   --  @param Filter nodes to be filtered from the closure
   --  @param Mask mapping to be applied to Map while computing the closure
   --  @return the set of nodes reachable from the node From in the graph Map
   --     on which Mask was applied which are not in Filter.

   function Avoid_Why3_Keyword (S : String) return String;
   --  @param S any string
   --  @return a string which is safe tu use as an identifier in Why3, i.e. is
   --    lowercase and does not correspond to a keyword

   function Short_Name (E : Entity_Id) return String;
   --  @param E any entity
   --  @return the actual name used for that entity in Why3 (as opposed to the
   --    name of the module)

   function Nth_Index_Rep_Type_No_Bool
     (E : Array_Kind_Id; Dim : Positive) return W_Type_Id;
   --  @param E an array type entity
   --  @param Dim specifies a dimension
   --  @return The rep type of the index entity which corresponds
   --    to the selected dimension or ew_int_id if it is bool

   function Type_Of_Node (N : Node_Id) return Type_Kind_Id;
   --  @param N any node
   --  @return the type of the node; if N is already a type, return that,
   --    otherwise return the Etype. Also, if the most underlying full view of
   --    a private type is in SPARK, that one is returned instead of the
   --    private type.

   function To_VC_Kind (R : Scalar_Check_Kind) return VC_Range_Kind
   is (case R is
         when RCK_Overflow              => VC_Overflow_Check,
         when RCK_FP_Overflow           => VC_FP_Overflow_Check,
         when RCK_Range                 => VC_Range_Check,
         when RCK_Length                => VC_Length_Check,
         when RCK_Index                 => VC_Index_Check,
         when RCK_Range_Not_First       => VC_Range_Check,
         when RCK_Range_Not_Last        => VC_Range_Check,
         when RCK_Overflow_Not_First    => VC_Overflow_Check,
         when RCK_FP_Overflow_Not_First => VC_FP_Overflow_Check,
         when RCK_Overflow_Not_Last     => VC_Overflow_Check,
         when RCK_FP_Overflow_Not_Last  => VC_FP_Overflow_Check);
   --  to convert a Scalar_Check_Kind to a VC_Kind

   function Build_Printing_Plan return Why_Node_Lists.List;
   --  Return a list of Theory Declarations which contains all theories of the
   --  WF_Main section and all their dependencies, topologically sorted.

   --  Context for the translation of expressions

   type Loop_Entry_Values is record
      Regular   : Ada_Node_To_Why_Id.Map;
      No_Checks : Ada_Node_To_Why_Id.Map;
   end record;
   --  For values at the beginning of the loop, store 2 tables depending on
   --  whether or not checks are mandated for the expression at the beginning
   --  of the loop. This is necessary to distinguish between references to the
   --  'Loop_Entry attribute and initial values introduced for frame
   --  conditions.

   type At_Value is record
      Name          : W_Identifier_Id;
      Overflow_Mode : Overflow_Mode_Kind;
   end record;
   --  Preserve the overflow policy of an At attribute at its label

   package At_Values is new
     Ada.Containers.Hashed_Maps
       (Key_Type        => Node_Id,
        Element_Type    => At_Value,
        Hash            => Node_Hash,
        Equivalent_Keys => "=");

   function Name_For_At
     (Attr : N_Attribute_Reference_Id; Overflow_Mode : Overflow_Mode_Kind)
      return W_Identifier_Id
   with Pre => Attribute_Name (Attr) = Name_At;
   --  Return the name to use for occurrences of Attr

   function Name_For_Loop_Entry
     (Attr : N_Attribute_Reference_Id) return E_Loop_Id
   with Pre => Attribute_Name (Attr) = Name_Loop_Entry;
   --  Returns the loop identifier of the loop to which the Loop_Entry
   --  attribute refers.

   function Name_For_Loop_Entry
     (Attr : N_Attribute_Reference_Id) return W_Identifier_Id
   with Pre => Attribute_Name (Attr) = Name_Loop_Entry;
   --  Returns the identifier to use for Attr

   function Name_For_Loop_Entry
     (Expr      : Node_Or_Entity_Id;
      Loop_Id   : E_Loop_Id;
      No_Checks : Boolean := False) return W_Identifier_Id;
   --  Returns the identifier to use for a Expr'Loop_Entry (Loop_Id)
   --  Can be called both on expressions and on identifiers.
   --  If No_Checks is True, no checks will be introduced for the value of
   --  Expr at the beginning of the loop.

   function Map_For_At (Label_Id : E_Label_Id) return At_Values.Map;
   --  Returns the map of identifiers to use for At attribute references
   --  associated with label Label_Id.

   function Map_For_Loop_Entry (Loop_Id : E_Loop_Id) return Loop_Entry_Values;
   --  Returns the maps of identifiers to use for Loop_Entry attribute
   --  references applying to loop Loop_Id.

   function Map_For_Old return Ada_Node_To_Why_Id.Map;
   --  Returns the map of identifiers to use for Old attribute references in
   --  the current subprogram.

   function Name_For_Old (N : Node_Id) return W_Identifier_Id;
   --  During the generation of code for detecting run-time errors in the
   --  postcondition, return the name to use for occurrences of N'Old.

   --  Register a node that appears with attribute 'Old; return a fresh Name_Id
   --  for this Node. This function is intended to be called by the code that
   --  translates expressions to Why (Gnat2why.Expr), which itself is called by
   --  Transform_Subprogram. For each call to this function, a declaration at
   --  the beginning of the Why program is generated.

   function Name_For_Loop_Index
     (Param_Id : Object_Kind_Id) return W_Identifier_Id;
   --  Returns a why identifier for a reference to 'Loop_Index on an entity
   --  Param_Id. A suitable Id is constructed if none exists.

   Target_Name : W_Identifier_Id := Why_Empty;
   --  Name to use for occurrences of target names @ in assignments. It should
   --  be equal to Why_Empty when we are not translating an assignment.

   Handled_Exception_Name : W_Identifier_Id := Why_Empty;
   --  Name to use for the current exception is exception handlers. It should
   --  be equal to Why_Empty when we are not translating an exception handler.

   Termination_Condition_Name : W_Identifier_Id := Why_Empty;
   --  Name to use for the evalution of the termination condition of the
   --  current subprogram if any.

   Specialized_Call_Params : Node_Maps.Map;
   --  Map specialized formal parameters to their actual function entities
   --  while translating a specialization. Save and restore this map around
   --  nested generation so that substitutions remain local to their context.

   function Get_Called_Entity_For_Proof (N : Node_Id) return Entity_Id
   with Pre => Nkind (N) in N_Subprogram_Call | N_Entry_Call_Statement | N_Op;
   --  Call SPARK_Atree.Get_Called_Entity and use Specialized_Call_Params to
   --  resolve indirect calls through specialized formals to their actual
   --  function entities.

private
   package Loop_Entry_Nodes is new
     Ada.Containers.Hashed_Maps
       (Key_Type        => Node_Id,
        Element_Type    => Loop_Entry_Values,
        Hash            => Node_Hash,
        Equivalent_Keys => "=");
   package At_Nodes is new
     Ada.Containers.Hashed_Maps
       (Key_Type        => Node_Id,
        Element_Type    => At_Values.Map,
        Hash            => Node_Hash,
        Equivalent_Keys => "=",
        "="             => At_Values."=");

   --  Mapping of all expressions whose 'Old attribute is used in the current
   --  postcondition to the translation of the corresponding expression in
   --  Why. Until 'Old is forbidden in the body, this is also used to translate
   --  occurrences of 'Old that are left by the frontend (for example, inside
   --  quantified expressions that are only preanalyzed).
   --
   --  The mapping is cleared before generating Why code for VC generation for
   --  the body and postcondition, filled during the translation, and used
   --  afterwards to generate the necessary copy instructions.

   Old_Map        : Ada_Node_To_Why_Id.Map;
   Loop_Entry_Map : Loop_Entry_Nodes.Map;
   At_Map         : At_Nodes.Map;

   --  Map loop parameter entities to the why identifier used for their
   --  Loop_Index attribute.

   Loop_Index_Map : Ada_Node_To_Why_Id.Map;

   function Map_For_Old return Ada_Node_To_Why_Id.Map
   is (Old_Map);

end Gnat2Why.Util;
