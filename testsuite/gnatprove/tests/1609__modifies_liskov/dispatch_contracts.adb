package body Dispatch_Contracts with SPARK_Mode is
   function Read (X : T) return Integer is
   begin
      return 42;
   end Read;

   function Volatile_Read (X : T) return Integer is
   begin
      return 42;
   end Volatile_Read;

   function Pure_Read (X : T) return Integer is (42);

   function Classwide_Read (X : T) return Integer is
   begin
      return 42;
   end Classwide_Read;

   procedure Write (X : in out T) with Refined_Post => X.F = 1 is
   begin
      X.F := 1;
   end Write;

   function Refined_Read (X : T) return Integer with
     Refined_Post => Refined_Read'Result = 42
   is
   begin
      return 42;
   end Refined_Read;

   procedure Check_Refinement is
      X : T'Class := T'(F => 0);
      V : Integer;
   begin
      Write (T (X));
      pragma Assert (X.F = 1); -- @ASSERT:PASS
      Write (X);
      pragma Assert (X.F = 1); -- Refined post unavailable at dispatching calls
      V := Refined_Read (X);
      pragma Assert (V = 42); -- @ASSERT:PASS
   end Check_Refinement;

   function Uncalled_Read (X : T) return Integer is
   begin
      return 42;
   end Uncalled_Read;

   function Modifies_Only (X : T) return Integer is
   begin
      Count := 0;
      return 42;
   end Modifies_Only;

   function Refined_Only (X : T) return Integer with
     Refined_Post => Refined_Only'Result = 42
   is
   begin
      return 42;
   end Refined_Only;

   function Combined (X : T) return Integer with
     Refined_Post => Combined'Result = 42
   is
   begin
      Count := 0;
      return 42;
   end Combined;
end Dispatch_Contracts;
