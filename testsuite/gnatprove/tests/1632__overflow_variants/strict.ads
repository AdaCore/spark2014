pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   procedure Variant_Check (X : Natural) with
     Global => null, Subprogram_Variant => (Decreases => (X + 1) - 1); --@OVERFLOW_CHECK:FAIL
end Strict;
