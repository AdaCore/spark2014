pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package Strict with SPARK_Mode is
   type Inv is private;
private
   type Inv is record
      F : Integer := Integer'Last;
   end record with Type_Invariant => Inv.F + 1 > Inv.F; --@OVERFLOW_CHECK:FAIL
end Strict;
