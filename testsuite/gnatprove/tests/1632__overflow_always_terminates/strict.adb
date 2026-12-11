pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package body Strict with SPARK_Mode is
   procedure Termination (X : Integer) is
   begin
      null;
   end Termination;
end Strict;
