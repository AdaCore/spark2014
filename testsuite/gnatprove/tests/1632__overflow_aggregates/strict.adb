pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package body Strict with SPARK_Mode is
   procedure Aggregate_Bound (X : Natural) is
      type Bits is array (Integer range <>) of Boolean;
   begin
      pragma Assert (Bits'((X + 1) - X => True) = Bits'(1 => True)); --@OVERFLOW_CHECK:FAIL
   end Aggregate_Bound;
end Strict;
