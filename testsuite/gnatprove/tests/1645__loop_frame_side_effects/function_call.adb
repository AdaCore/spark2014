pragma Extensions_Allowed (On);

procedure Function_Call with SPARK_Mode is
   X : Integer := 0;

   function Increment return Integer
     with Side_Effects,
          Global => (In_Out => X),
          Pre => X < Integer'Last,
          Post => X = X'Old + 1 and Increment'Result = 0;

   function Increment return Integer is
   begin
      X := X + 1;
      return 0;
   end Increment;
begin
   while X = 0 loop
      C : constant Integer := X;
      Y : Integer := Increment;
      D : constant Integer := X;
      pragma Loop_Invariant (True);
      pragma Assert (C = X); --@ASSERT:FAIL
      pragma Assert (D = X); --@ASSERT:PASS
      exit;
   end loop;
end Function_Call;
