procedure Result_Overloads with SPARK_Mode is
   package P is
      type Root is tagged null record;
      function "=" (X, Y : Root) return Integer is (0);
      function "=" (X, Y : Root) return Boolean is (True);
      type Child is new Root with null record;
   end P;

   --  The non-Boolean overload is an ordinary dispatching operation.

   procedure Check_Integer (X, Y : P.Root'Class) with Pre => True;
   procedure Check_Integer (X, Y : P.Root'Class) is
      I : constant Integer := P."=" (X, Y); --@TAG_CHECK:FAIL
      pragma Unreferenced (I);
   begin
      null;
   end Check_Integer;

   X : P.Root'Class := P.Root'(null record);
   Y : P.Root'Class := P.Child'(null record);
begin
   pragma Assert (not P."=" (X, Y)); --@ASSERT:PASS
end Result_Overloads;
