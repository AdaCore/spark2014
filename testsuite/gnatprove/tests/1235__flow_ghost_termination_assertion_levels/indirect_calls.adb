pragma Assertion_Level (B);
pragma Assertion_Level (A, Depends => B);
pragma Assertion_Level (C);
pragma Assertion_Level (D);

procedure Indirect_Calls with SPARK_Mode is
   pragma Assertion_Policy
     (A => Ignore, B => Ignore, C => Ignore, D => Check);

   --  Neither the access type nor the designated procedure is ghost.
   type Callback is not null access procedure;

   procedure Nonterminating with Global => null, Always_Terminates => False is
   begin
      loop
         null;
      end loop;
   end Nonterminating;

   Ordinary_Pointer : constant Callback := Nonterminating'Access;
   Pointer_A : constant Callback := Nonterminating'Access with Ghost => A;
   Pointer_B : constant Callback := Nonterminating'Access with Ghost => B;
   Pointer_C : constant Callback := Nonterminating'Access with Ghost => C;
   Pointer_D : constant Callback := Nonterminating'Access with Ghost => D;

   procedure Caller_A with Ghost => A, Global => null is
   begin
      Pointer_A.all; --  Same level @TERMINATION:NONE
      Pointer_B.all; --  Caller depends on callee level @TERMINATION:NONE
      Pointer_C.all; --  Independent levels @TERMINATION:FAIL
   end Caller_A;

   procedure Caller_B with Ghost => B, Global => null is
   begin
      Pointer_A.all; --  Reverse dependency @TERMINATION:FAIL
   end Caller_B;

   procedure Caller_D with Ghost => D, Global => null is
   begin
      Pointer_D.all; --  Same checked level @TERMINATION:NONE
   end Caller_D;
begin
   Ordinary_Pointer.all; --  Non-ghost call @TERMINATION:NONE
   Pointer_A.all; --  Non-ghost caller, ignored ghost object @TERMINATION:FAIL
   Pointer_D.all; --  Non-ghost caller, checked ghost object @TERMINATION:FAIL
end Indirect_Calls;
