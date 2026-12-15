procedure Generic_Actual_Depends_On_Pre (X : in out Integer; R : out Integer)
with SPARK_Mode, Pre => X = 1
is
   function Checked_Index (I : Integer) return Positive
   is (1)
   with Pre => I = 1;
   type Vector is array (Positive range <>) of Integer;
   A     : Vector (1 .. 1) := (others => 2);
   generic
      Value : in out Integer;
   procedure Copy (Result : out Integer);
   procedure Copy (Result : out Integer) is
   begin
      Result := Value;
   end Copy;
   function Set_Zero (Y : out Integer) return Integer
   with Side_Effects, Post => Y = 0 and Set_Zero'Result = 2
   is
   begin
      Y := 0;
      return 2;
   end Set_Zero;
   Dummy : Integer := Set_Zero (X);
   procedure Instance is new Copy (A (Checked_Index (X)));
begin
   Instance (R);
   pragma Assert (Dummy = R);
end Generic_Actual_Depends_On_Pre;
