pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package body Strict with SPARK_Mode is
   procedure Modify_Index (A : in out Arr; X : Natural) is
   begin
      A (1) := 0;
   end Modify_Index;

   procedure Modify_Guard (A : in out Arr; X : Integer) is
   begin
      A := (others => 0);
   end Modify_Guard;
end Strict;
