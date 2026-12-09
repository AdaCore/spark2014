procedure Package_Instance (X : out Integer) with SPARK_Mode is
   generic
   package Empty is
   end Empty;
   function Set_One (Y : out Integer) return Integer
   with Side_Effects, Post => Y = 1 and Set_One'Result = 2
   is
   begin
      Y := 1;
      return 2;
   end Set_One;
   Y : constant Integer := Set_One (X);
   package Instance is new Empty;
begin
   pragma Assert (X = 1 and Y = 2);
end Package_Instance;
