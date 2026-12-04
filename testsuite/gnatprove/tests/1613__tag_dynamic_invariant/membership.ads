package Membership with SPARK_Mode is
   type Root is tagged null record;
   type Child is new Root with null record;
   procedure Check_Classwide (X : Child'Class);
   procedure Check_Specific (X : Child) with Extensions_Visible;
   procedure Check_Unknown (X : Child'Class);

   type Grandchild is new Child with null record;
   type Sibling is new Root with null record;

   procedure Check_Descendant;
end Membership;
