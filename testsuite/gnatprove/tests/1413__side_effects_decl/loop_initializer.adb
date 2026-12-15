procedure Loop_Initializer (X : in out Integer)
with SPARK_Mode, Pre => X = 0, Post => X = 2
is
   function Bump (Y : in out Integer) return Integer
   with
     Side_Effects,
     Pre  => Y < Integer'Last,
     Post => Y = Y'Old + 1 and Bump'Result = Y
   is
   begin
      Y := Y + 1;
      return Y;
   end Bump;
begin
   for I in 1 .. 2 loop
      declare
         Y : constant Integer := Bump (X);
      begin
         pragma Assert (Y = I);
      end;
      pragma Loop_Invariant (X = I);
   end loop;
end Loop_Initializer;
