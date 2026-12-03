package body Liskov with SPARK_Mode is
   procedure Update (X : in out Root) is
   begin
      X.F := 0;
   end Update;
end Liskov;
