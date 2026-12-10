pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package Eliminated with SPARK_Mode is
   type Inv is private;
private
   type Inv is record
      F : Integer := Integer'Last;
   end record with Type_Invariant => Inv.F + 1 > Inv.F;
end Eliminated;
