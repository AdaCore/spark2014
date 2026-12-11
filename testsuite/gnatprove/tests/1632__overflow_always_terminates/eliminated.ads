pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package Eliminated with SPARK_Mode is
   procedure Termination (X : Integer) with
     Global => null, Always_Terminates => X + 1 > X;
end Eliminated;
