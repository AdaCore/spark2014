with Operations; use Operations;
procedure Check_Modifies with SPARK_Mode is
   X : Root'Class := Root'(F => 1, G => 42);
   Y : Root'Class := Root'(F => 1, G => 42);
   Z : Root'Class := Root'(F => 1, G => 42);
begin
   No_Classwide_Post (Root (X));
   pragma Assert (X.G = 42); -- @ASSERT:PASS
   No_Classwide_Post (Y);
   pragma Assert (Y.F = 0); -- @ASSERT:PASS
   pragma Assert (Y.G = 42); -- Modifies unavailable at dispatching calls
   No_Specific_Post (Z);
   pragma Assert (Z.G = 42); -- @ASSERT:PASS
end Check_Modifies;
