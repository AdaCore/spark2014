with Dispatch_Contracts; use Dispatch_Contracts;
procedure Check_Dispatch with SPARK_Mode is
   X : T'Class := T'(F => 0);
   V : Integer;
begin
   V := Read (T (X));
   pragma Assert (V = 42); -- @ASSERT:PASS
   V := Read (X);
   pragma Assert (V = 42); -- Specific post unavailable at dispatching calls
   V := Volatile_Read (X);
   pragma Assert (V = 42); -- Specific post unavailable at dispatching calls
   V := Pure_Read (X);
   pragma Assert (V = 42); -- @ASSERT:PASS
   V := Classwide_Read (X);
   pragma Assert (V = 42); -- @ASSERT:PASS
   --  The limitation is reported on the primitive's contract, not its calls
   Write (X);
end Check_Dispatch;
