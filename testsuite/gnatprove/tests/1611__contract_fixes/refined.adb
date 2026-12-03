package body Refined with SPARK_Mode is
   procedure Update (X : out Integer) with
     Refined_Post => X >= 0 -- @REFINED_POST:FAIL
   is
   begin
      Set_Value (X);
   end Update;

   procedure With_Function (X : out Integer) with
     Refined_Post => X = 0 -- @REFINED_POST:PASS
   is
   begin
      X := 0;
   end With_Function;
end Refined;
