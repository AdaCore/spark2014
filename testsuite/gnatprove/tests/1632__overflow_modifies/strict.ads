pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   type Arr is array (Positive range 1 .. 2) of Integer;
   procedure Modify_Index (A : in out Arr; X : Natural) with
     Global => null, Modifies => A ((X + 1) - X); --@OVERFLOW_CHECK:FAIL
   procedure Modify_Guard (A : in out Arr; X : Integer) with
     Global => null, Modifies => (A when X + 1 > X); --@OVERFLOW_CHECK:FAIL
end Strict;
