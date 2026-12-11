pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   procedure DIC_At_Use (X : Integer) with Global => null;
   type D is private with
     Default_Initial_Condition => Value (D) + 1 > Value (D); --@OVERFLOW_CHECK:FAIL
   function Value (X : D) return Integer;
private
   type D is record
      F : Integer := Integer'Last;
   end record;
   function Value (X : D) return Integer is (X.F);
end Strict;
