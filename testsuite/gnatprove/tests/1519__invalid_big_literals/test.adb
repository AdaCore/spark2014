with Ada.Numerics.Big_Numbers.Big_Integers;

procedure Test with SPARK_Mode is
   package BI renames Ada.Numerics.Big_Numbers.Big_Integers;
   use type BI.Big_Integer;

   Bad_Underscore : constant BI.Valid_Big_Integer :=
     BI.From_String ("123456789012345678901234567890123456789_");
begin
   pragma Assert (BI.From_String (" ") ** 2 = Bad_Underscore);
end Test;
