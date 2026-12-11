pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package Eliminated with SPARK_Mode is
   type Arr is array (Positive range 1 .. 2) of Integer;
   procedure Modify_Index (A : in out Arr; X : Natural) with
     Global => null, Modifies => A ((X + 1) - X);
   procedure Modify_Guard (A : in out Arr; X : Integer) with
     Global => null, Modifies => (A when X + 1 > X);
end Eliminated;
