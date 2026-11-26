pragma Assertion_Level (B);
pragma Assertion_Level (A, Depends => B);
pragma Assertion_Level (C);

procedure Levels with SPARK_Mode is
   pragma Assertion_Policy (A => Ignore, B => Ignore, C => Ignore);

   procedure Conditional_A (Terminates : Boolean) with
     Ghost => A, Import, Global => null, Always_Terminates => Terminates;
   procedure Conditional_B (Terminates : Boolean) with
     Ghost => B, Import, Global => null, Always_Terminates => Terminates;
   procedure Conditional_C (Terminates : Boolean) with
     Ghost => C, Import, Global => null, Always_Terminates => Terminates;

   procedure Caller_A (Terminates : Boolean) with
     Ghost => A, Global => null, Always_Terminates => Terminates
   is
   begin
      Conditional_A (Terminates); --  @TERMINATION:PASS
      Conditional_B (Terminates); --  @TERMINATION:PASS
      Conditional_C (Terminates); --  @TERMINATION:FAIL
      Conditional_C (True);       --  @TERMINATION:PASS
   end Caller_A;

   procedure Caller_B (Terminates : Boolean) with
     Ghost => B, Global => null, Always_Terminates => Terminates
   is
   begin
      Conditional_A (Terminates); --  @TERMINATION:FAIL
   end Caller_B;
begin
   null;
end Levels;
