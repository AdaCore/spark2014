procedure Global_Variable_Initializer (X : out Integer) with SPARK_Mode is
   function Set_One return Integer
   with
     Side_Effects,
     Global => (Output => X),
     Post   => X = 1 and Set_One'Result = 2
   is
   begin
      X := 1;
      return 2;
   end Set_One;
   Value : Integer := Set_One;
begin
   pragma Assert (X = 1 and Value = 2);
end Global_Variable_Initializer;
