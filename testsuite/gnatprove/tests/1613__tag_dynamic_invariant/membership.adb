package body Membership with SPARK_Mode is
   procedure Check_Classwide (X : Child'Class) is
   begin
      pragma Assert (X in Child'Class);
      pragma Assert (Root'Class (X) in Child'Class);
   end Check_Classwide;

   procedure Check_Specific (X : Child) is
   begin
      pragma Assert (Root'Class (X) in Child'Class);
   end Check_Specific;

   procedure Check_Descendant is
      X : Grandchild;
   begin
      Check_Classwide (X);
      Check_Specific (Child (X));
      pragma Assert (Root'Class (X) in Child'Class);
      pragma Assert (Root'Class (X) not in Sibling'Class);
   end Check_Descendant;

   procedure Check_Unknown (X : Child'Class) is
   begin
      --  Compatibility with Child does not fix the dynamic tag
      pragma Assert (X in Child); -- @ASSERT:FAIL
   end Check_Unknown;
end Membership;
