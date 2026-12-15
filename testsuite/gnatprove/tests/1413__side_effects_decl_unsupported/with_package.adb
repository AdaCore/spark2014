procedure With_Package (X : in out Integer) with SPARK_Mode, Pre => X = 0 is
   function Update (Y : out Integer) return Integer
   with Side_Effects, Post => Y = 1
   is
   begin
      Y := 1;
      return 0;
   end Update;

   Dummy : Integer := Update (X);
   package Inner is
      pragma Assert (X = 0);
   end Inner;
begin
   null;
end With_Package;
