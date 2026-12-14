package Constraints with SPARK_Mode is
   subtype Small is Integer range 1 .. 10;
   type Bits is array (Positive range <>) of Boolean;
   type Rec (D : Integer) is record
      B : Boolean;
   end record;

   function Scalar_Bound (X : Integer) return Boolean is
     (declare
         C : constant Small range X .. 10 := 10; --@RANGE_CHECK:FAIL
      begin
         C = 10)
     with Pre => X <= 10;

   function Array_Bound (X : Integer) return Boolean is
     (declare
         C : constant Bits (X .. X) := (others => True); --@RANGE_CHECK:FAIL
      begin
         C'Length = 1);

   function Discriminant (X : Natural) return Boolean is
     (declare
         C : constant Rec ((X + 1) - X) := (1, True); --@OVERFLOW_CHECK:FAIL
      begin
         C.B);

   function Unused (X : Integer) return Boolean is
     (declare
         C : constant Bits (X .. X) := (others => True); --@RANGE_CHECK:FAIL
      begin
         True);

   function Valid (X : Positive) return Boolean is
     (declare
         C : constant Bits (X .. X) := (others => True); --@RANGE_CHECK:PASS
      begin
         C (X));
end Constraints;
