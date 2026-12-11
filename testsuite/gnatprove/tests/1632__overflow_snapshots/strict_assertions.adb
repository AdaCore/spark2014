pragma Overflow_Mode (General => Minimized, Assertions => Strict);
pragma Extensions_Allowed (All_Extensions);
procedure Strict_Assertions
  (X : in out Integer; Y : in out Long_Long_Integer; B : out Boolean)
with SPARK_Mode
is
begin
   <<L>>
   B := X + 1 > X;
   X := 0;
   Y := 0;
   pragma Assert (Boolean'(X + 1 > X)'At (L)); --@OVERFLOW_CHECK:FAIL
   pragma Assert (Boolean'(Y + 1 > Y)'At (L)); --@OVERFLOW_CHECK:FAIL
end Strict_Assertions;
