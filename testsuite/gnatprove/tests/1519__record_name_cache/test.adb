procedure Test with SPARK_Mode is
   type Root (D : Boolean) is tagged record
      F : Integer;
   end record;

   type Child is new Root with record
      G : Integer;
   end record;

   C : Child := (D => True, F => 0, G => 1);
   R : Root := Root (C);
begin
   pragma Assert (R.D);
end Test;
