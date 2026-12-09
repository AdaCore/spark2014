procedure Update (X : in out Integer) with SPARK_Mode is
   subtype S is Integer range X .. 10;
begin
   X := X + 1;
end Update;
