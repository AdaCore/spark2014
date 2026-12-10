package body Operators with SPARK_Mode is
   function "=" (L, R : Integer) return Boolean is
      pragma Unreferenced (L, R);
   begin
      return V;
   end "=";

   function "<" (L, R : Integer) return Boolean is
      pragma Unreferenced (L, R);
   begin
      return V;
   end "<";

   function ">" (L, R : Integer) return Boolean is
      pragma Unreferenced (L, R);
   begin
      return V;
   end ">";

   function "<=" (L, R : Integer) return Boolean is
      pragma Unreferenced (L, R);
   begin
      return V;
   end "<=";

   function ">=" (L, R : Integer) return Boolean is
      pragma Unreferenced (L, R);
   begin
      return V;
   end ">=";

   function "not" (X : Boolean) return Boolean is
      pragma Unreferenced (X);
   begin
      return V;
   end "not";
begin
   Eq_Result := Integer'(1) = Integer'(2); --  @GLOBAL:CHECK
   Ne_Result := Integer'(1) /= Integer'(2); --  @GLOBAL:CHECK
   Lt_Result := Integer'(1) < Integer'(2); --  @GLOBAL:CHECK
   Gt_Result := Integer'(1) > Integer'(2); --  @GLOBAL:CHECK
   Le_Result := Integer'(1) <= Integer'(2); --  @GLOBAL:CHECK
   Ge_Result := Integer'(1) >= Integer'(2); --  @GLOBAL:CHECK
   Prefix_Result := "=" (Integer'(1), Integer'(2)); --  @GLOBAL:CHECK
   Not_Result := not Boolean'(False); --  @GLOBAL:CHECK
end Operators;
