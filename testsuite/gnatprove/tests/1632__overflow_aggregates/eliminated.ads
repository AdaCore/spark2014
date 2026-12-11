pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package Eliminated with SPARK_Mode is
   procedure Aggregate_Bound (X : Natural) with Global => null;
end Eliminated;
