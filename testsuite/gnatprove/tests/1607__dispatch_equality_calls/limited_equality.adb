procedure Limited_Equality with SPARK_Mode is
   package P is
      type T is tagged limited null record;
      function "=" (X, Y : T) return Boolean is (True);
      type Child is new T with null record;
      type Grandchild is new Child with null record;
      type Sibling is new T with null record;
   end P;
   use P;

   --  The Boolean equality exception also applies to limited tagged types.

   procedure Check (X, Y : T'Class) with
     Pre => X not in Child'Class and Y in Child'Class;
   procedure Check (X, Y : T'Class) is
   begin
      pragma Assert (not P."=" (X, Y)); --@ASSERT:PASS
      pragma Assert (not (X = Y)); --@ASSERT:PASS
   end Check;

   --  These calls use inherited equality through multiple derivations.

   procedure Check_Inherited (X, Y : Child'Class) with
     Pre => X not in Grandchild'Class and Y in Grandchild'Class;
   procedure Check_Inherited (X, Y : Child'Class) is
   begin
      pragma Assert (not P."=" (X, Y)); --@ASSERT:PASS
      pragma Assert (not (X = Y)); --@ASSERT:PASS
   end Check_Inherited;

   R : Sibling := (null record);
   C : Child := (null record);
   G : Grandchild := (null record);
begin
   Check (R, C);
   Check_Inherited (C, G);
end Limited_Equality;
