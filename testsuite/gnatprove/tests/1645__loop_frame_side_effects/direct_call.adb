pragma Extensions_Allowed (On);

procedure Direct_Call with SPARK_Mode is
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
      C : constant Integer := Increment;
      pragma Loop_Invariant (True);
      exit;
   end loop;
end Direct_Call;
