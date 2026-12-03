procedure Test with SPARK_Mode is
   type Root (D : Positive) is tagged record
      F : Integer;
   end record;
   type Child is new Root with null record;

   procedure Reset (X : not null access Root'Class) with
     Global => null, Post => X.F = 0;
   procedure Reset (X : not null access Root'Class) is
   begin
      X.F := 0;
   end Reset;

   procedure Reset_Both (X, Y : not null access Root'Class) with
     Global => null, Post => X.F = 0 and Y.F = 0;
   procedure Reset_Both (X, Y : not null access Root'Class) is
   begin
      X.F := 0;
      Y.F := 0;
   end Reset_Both;

   procedure Reset_If_Present (X : access Root'Class) with
     Global => null, Post => True;
   procedure Reset_If_Present (X : access Root'Class) is
   begin
      if X /= null then
         X.F := 0;
      end if;
   end Reset_If_Present;

   X : aliased Root'Class := Child'(D => 1, F => 1);
   Y : aliased Root'Class := Child'(D => 2, F => 1);
begin
   declare
      B : access Root'Class := X'Access;
      C : access Root'Class := Y'Access;
   begin
      Reset (B);
      pragma Assert (B.all in Child); -- @ASSERT:PASS
      pragma Assert (B.D = 1); -- @ASSERT:PASS
      pragma Assert (Child (B.all).F = 0); -- @TAG_CHECK:PASS @ASSERT:PASS

      --  Preservation facts must accumulate for all access parameters
      Reset_Both (B, C);
      pragma Assert (B.all in Child and C.all in Child); -- @ASSERT:PASS
      pragma Assert (B.D = 1 and C.D = 2); -- @ASSERT:PASS

      Reset_If_Present (B);
      pragma Assert (B /= null and then B.all in Child); -- @ASSERT:PASS
      Reset_If_Present (null);
   end;
   pragma Assert (X in Child and Y in Child); -- @ASSERT:PASS
   --  Mutable fields need not retain their initial values
   pragma Assert (X.F = 1); -- @ASSERT:FAIL
end Test;
