pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package Eliminated with SPARK_Mode is
   procedure Variant_Check (X : Natural) with
     Global => null, Subprogram_Variant => (Decreases => (X + 1) - 1);
end Eliminated;
