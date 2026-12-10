pragma Overflow_Mode (General => Strict, Assertions => Minimized);
pragma Extensions_Allowed (All_Extensions);
procedure Minimized_Assertions
  (X : in out Integer; Y : in out Long_Long_Integer; B : out Boolean)
with SPARK_Mode
is
begin
   <<L>>
   B := X + 1 > X; --@OVERFLOW_CHECK:FAIL
   X := 0;
   Y := 0;
   pragma Assert (Boolean'(X + 1 > X)'At (L));
   pragma Assert (Boolean'(Y + 1 > Y)'At (L)); --@OVERFLOW_CHECK:FAIL
end Minimized_Assertions;
