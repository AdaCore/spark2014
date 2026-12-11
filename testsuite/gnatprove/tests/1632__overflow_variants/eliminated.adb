pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package body Eliminated with SPARK_Mode is
   procedure Variant_Check (X : Natural) is
   begin
      if X > 0 then
         Variant_Check (X - 1);
      end if;
   end Variant_Check;
end Eliminated;
