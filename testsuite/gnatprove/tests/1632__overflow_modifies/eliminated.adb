pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
package body Eliminated with SPARK_Mode is
   procedure Modify_Index (A : in out Arr; X : Natural) is
   begin
      A (1) := 0;
   end Modify_Index;

   procedure Modify_Guard (A : in out Arr; X : Integer) is
   begin
      A := (others => 0);
   end Modify_Guard;
end Eliminated;
