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
   Eq_Result := Integer'(1) = Integer'(2);
   Ne_Result := Integer'(1) /= Integer'(2);
   Lt_Result := Integer'(1) < Integer'(2);
   Gt_Result := Integer'(1) > Integer'(2);
   Le_Result := Integer'(1) <= Integer'(2);
   Ge_Result := Integer'(1) >= Integer'(2);
   Prefix_Result := "=" (Integer'(1), Integer'(2));
   Not_Result := not Boolean'(False);
end Operators;
