pragma Assertion_Level (B);
pragma Assertion_Level (A, Depends => B);
pragma Assertion_Level (C);
pragma Assertion_Level (D);

procedure Checked_Indirect_Calls with SPARK_Mode is
   pragma Assertion_Policy (A => Check, B => Check, C => Check, D => Check);

   type Callback is not null access procedure;

   procedure Nonterminating with Global => null, Always_Terminates => False is
   begin
      loop
         null;
      end loop;
   end Nonterminating;

   Pointer_A : constant Callback := Nonterminating'Access with Ghost => A;
   Pointer_B : constant Callback := Nonterminating'Access with Ghost => B;
   Pointer_C : constant Callback := Nonterminating'Access with Ghost => C;
   Pointer_D : constant Callback := Nonterminating'Access with Ghost => D;

   --  All objects are checked, so these calls are legal. D does not depend
   --  on A, B, or C, so calls through those objects must terminate.
   procedure Caller_D with Ghost => D, Global => null is
   begin
      Pointer_A.all; --  @TERMINATION:FAIL
      Pointer_B.all; --  @TERMINATION:FAIL
      Pointer_C.all; --  @TERMINATION:FAIL
      Pointer_D.all; --  @TERMINATION:NONE
   end Caller_D;
begin
   null;
end Checked_Indirect_Calls;
