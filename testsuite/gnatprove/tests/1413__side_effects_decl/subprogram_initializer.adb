procedure Subprogram_Initializer (X : in out Integer)
with SPARK_Mode, Pre => X = 0, Post => X = 2
is
   generic
   package Uninstantiated is
   end Uninstantiated;

   function Bump (Y : in out Integer) return Integer
   with
     Side_Effects,
     Exceptional_Cases => (others => False),
     Pre               => Y < Integer'Last,
     Post              => Y = Y'Old + 1 and Bump'Result = Y
   is
   begin
      Y := Y + 1;
      return Y;
   end Bump;

   First  : constant Integer := Bump (X);
   Second : Integer := Bump (X);
begin
   pragma Assert (First = 1 and Second = 2);
end Subprogram_Initializer;
