pragma Assertion_Level (B);
pragma Assertion_Level (A, Depends => B);
pragma Assertion_Level (C);

procedure Levels with SPARK_Mode is
   pragma Assertion_Policy (A => Ignore, B => Ignore, C => Ignore);

   procedure Stop_A with
     Ghost => A, Import, Global => null, Always_Terminates => False;
   procedure Stop_B with
     Ghost => B, Import, Global => null, Always_Terminates => False;
   procedure Stop_C with
     Ghost => C, Import, Global => null, Always_Terminates => False;

   function Stop return Boolean with
     Import, Global => null, Side_Effects, Always_Terminates => False;

   procedure Caller_A with Ghost => A, Global => null is
   begin
      Stop_A; --  Same level: no independent termination check @TERMINATION:NONE
      Stop_B; --  Caller A depends on callee B: no independent check @TERMINATION:NONE
      Stop_C; --  Independent levels: termination check @TERMINATION:FAIL
   end Caller_A;

   procedure Caller_B with Ghost => B, Global => null is
   begin
      Stop_A; --  Callee A depends on caller B: termination check @TERMINATION:FAIL
   end Caller_B;

   procedure Function_Caller with Ghost => B, Global => null is
      Same_Level : Boolean with Ghost => B;
      Reverse_Dependency : Boolean with Ghost => A;
   begin
      Same_Level := Stop; --  Same level: no independent check @TERMINATION:NONE
      Reverse_Dependency := Stop; --  Reverse dependency: termination check @TERMINATION:FAIL
   end Function_Caller;

   procedure Ordinary_Caller with Global => null is
      Value : Boolean with Ghost => B;
   begin
      Value := Stop; --  Non-ghost to ghost: termination check @TERMINATION:FAIL
      Stop_A; --  Non-ghost to ghost: termination check @TERMINATION:FAIL
   end Ordinary_Caller;
begin
   null;
end Levels;
