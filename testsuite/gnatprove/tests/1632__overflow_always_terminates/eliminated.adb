pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package body Eliminated with SPARK_Mode is
   procedure Termination (X : Integer) is
   begin
      null;
   end Termination;
end Eliminated;
