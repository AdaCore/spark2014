pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   procedure Termination (X : Integer) with
     Global => null, Always_Terminates => X + 1 > X; --@OVERFLOW_CHECK:FAIL
end Strict;
