pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   procedure Aggregate_Bound (X : Natural) with Global => null;
end Strict;
