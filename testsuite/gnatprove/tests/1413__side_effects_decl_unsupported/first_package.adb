procedure First_Package (X : out Integer) with SPARK_Mode is
   function Update (Y : out Integer) return Integer
   with Side_Effects, Post => Y = 1
   is
   begin
      Y := 1;
      return 0;
   end Update;
begin
   declare
      package P is
      end P;
      Dummy : Integer := Update (X);
   begin
      null;
   end;
end First_Package;
