pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package body Eliminated with SPARK_Mode is
   procedure Aggregate_Bound (X : Natural) is
      type Bits is array (Integer range <>) of Boolean;
   begin
      pragma Assert (Bits'((X + 1) - X => True) = Bits'(1 => True));
   end Aggregate_Bound;
end Eliminated;
