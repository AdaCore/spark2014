procedure Side_Effect_Case (Choice : Boolean; X : out Integer)
  with SPARK_Mode, Post => X = 1
is
   function Set_One (Y : out Integer) return Integer
     with Side_Effects, Post => Y = 1 and Set_One'Result = 2
   is
   begin
      Y := 1;
      return 2;
   end Set_One;

  Value : constant Integer :=
     (case Choice is when True => Set_One (X), when False => Set_One (X));

begin
   pragma Assert (Value = 2);
end Side_Effect_Case;
