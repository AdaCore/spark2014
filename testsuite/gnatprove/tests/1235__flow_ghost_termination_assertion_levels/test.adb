pragma Assertion_Level (A);
pragma Assertion_Level (B);

procedure Test with SPARK_Mode is
   pragma Assertion_Policy (A => Check);
   pragma Assertion_Policy (B => Ignore);

   procedure Proc;
   procedure Ghost_Proc with Ghost;
   procedure Ghost_A_Proc with Ghost => A;
   procedure Ghost_B_Proc with Ghost => B;

   procedure Proc is
   begin
      Ghost_Proc; --  @TERMINATION:FAIL
   end Proc;

   procedure Ghost_A_Proc is
   begin
      Ghost_B_Proc; --  @TERMINATION:FAIL
   end Ghost_A_Proc;

   procedure Ghost_Proc is begin
   loop null; end loop; end;

   procedure Ghost_B_Proc is begin
   loop null; end loop; end;
begin
   Proc;
   Ghost_A_Proc; --  @TERMINATION:FAIL
end Test;
