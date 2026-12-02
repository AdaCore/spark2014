procedure Equality_Calls with SPARK_Mode is
   package P is
      type Root is tagged record
         F : Integer;
      end record;

      function "=" (X : Root; Y : Integer) return Boolean is (True);
      function "=" (X, Y : Root) return Boolean is (True);
      function Compare (X, Y : Root) return Boolean is (True);

      type Child is new Root with null record;
      overriding function "=" (X, Y : Child) return Boolean is (True);
      type Grandchild is new Child with null record;
   end P;

   package Classwide_Op is
      function "=" (X, Y : P.Root'Class) return Boolean is (True);
   end Classwide_Op;

   package Nonprimitive_Op is
      function "=" (X, Y : P.Root) return Boolean is (False);
   end Nonprimitive_Op;

   package Private_Types is
      type Root is tagged private;
      function "=" (X, Y : Root) return Boolean;
      function Make return Root;
      type Child is new Root with private;
      function Make return Child;
   private
      type Root is tagged null record;
      function "=" (X, Y : Root) return Boolean is (True);
      function Make return Root is (null record);
      type Child is new Root with null record;
      function Make return Child is (null record);
   end Private_Types;

   package Predefined is
      type Root is tagged null record;
      type Child is new Root with null record;
   end Predefined;

   --  Ordinary primitives still require matching tags.

   procedure Check_Compare (X, Y : P.Root'Class) with Pre => True;
   procedure Check_Compare (X, Y : P.Root'Class) is
      B : constant Boolean := P.Compare (X, Y); --@TAG_CHECK:FAIL
      pragma Unreferenced (B);
   begin
      null;
   end Check_Compare;

   procedure Check_Equal (X, Y : P.Root'Class) with Pre => True;
   procedure Check_Equal (X, Y : P.Root'Class) is
   begin
      if X not in P.Child'Class and Y in P.Child'Class then
         pragma Assert (not P."=" (X, Y)); --@ASSERT:PASS
      end if;
   end Check_Equal;

   X : P.Root'Class := P.Root'(F => 1);
   Y : P.Root'Class := P.Child'(F => 2);
   Z : P.Root'Class := P.Grandchild'(F => 3);
   Y2 : P.Root'Class := P.Child'(F => 4);
   A : Private_Types.Root'Class := Private_Types.Root'(Private_Types.Make);
   B : Private_Types.Root'Class := Private_Types.Child'(Private_Types.Make);
   C : Predefined.Root'Class := Predefined.Root'(null record);
   D : Predefined.Root'Class := Predefined.Child'(null record);
begin
   pragma Assert (not P."=" (X, Y)); --@ASSERT:PASS
   pragma Assert (P."/=" (X, Y)); --@ASSERT:PASS
   pragma Assert (not P."=" (Y, Z)); --@ASSERT:PASS
   pragma Assert (P."=" (Y, Y2)); --@ASSERT:PASS
   pragma Assert (P."=" (Y, 0)); --@ASSERT:PASS
   pragma Assert (P."=" (P.Root (X), P.Root (Y))); --@ASSERT:PASS
   pragma Assert (Classwide_Op."=" (X, Y)); --@ASSERT:PASS
   pragma Assert (not Nonprimitive_Op."=" (P.Root (X), P.Root (Y))); --@ASSERT:PASS
   pragma Assert (not Private_Types."=" (A, B)); --@ASSERT:PASS
   pragma Assert (not Predefined."=" (C, D)); --@ASSERT:PASS
   Check_Equal (X, Y);
end Equality_Calls;
