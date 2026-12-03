package Refined with SPARK_Mode is
   procedure Set_Value (X : out Integer) with Import, Global => null;
   function Is_Zero (X : Integer) return Boolean with Import, Global => null;

   --  Only the refined postcondition check should suggest a contract for
   --  Set_Value. The visible postcondition is checked from Refined_Post.

   procedure Update (X : out Integer) with
     Post => X = 0; -- @POSTCONDITION:FAIL

   --  No targeted fix for the implication, even when the visible contract
   --  calls a function without a postcondition.

   procedure With_Function (X : out Integer) with
     Post => Is_Zero (X); -- @POSTCONDITION:FAIL
end Refined;
