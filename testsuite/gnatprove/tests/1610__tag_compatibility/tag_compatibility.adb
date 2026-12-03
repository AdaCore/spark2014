procedure Tag_Compatibility with SPARK_Mode is
   type Root is tagged null record;
   type Child is new Root with null record;
   type Grandchild is new Child with null record;
   type Sibling is new Root with null record;

   type Limited_Root is tagged limited null record;
   type Limited_Child is new Limited_Root with null record;

   R : Root;
   C : Child;
   G : Grandchild;
   S : Sibling;
   L : Limited_Root;
begin
   pragma Assert (Root'Class (R) not in Child'Class); -- @ASSERT:PASS
   pragma Assert (Root'Class (R) not in Grandchild'Class); -- @ASSERT:PASS
   pragma Assert (Root'Class (C) in Child'Class); -- @ASSERT:PASS
   pragma Assert (Root'Class (G) in Child'Class); -- @ASSERT:PASS
   pragma Assert (Root'Class (C) not in Grandchild'Class); -- @ASSERT:PASS
   pragma Assert (Root'Class (S) not in Child'Class); -- @ASSERT:PASS
   pragma Assert
     (Limited_Root'Class (L) not in Limited_Child'Class); -- @ASSERT:PASS
end Tag_Compatibility;
