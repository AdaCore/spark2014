procedure Initializer_Exception (R : out Integer)
with SPARK_Mode, Post => R = 2
is
   E : exception;
   function Fail (Do_Raise : Boolean) return Integer
   with
     Side_Effects,
     Exceptional_Cases => (E => Do_Raise),
     Post              => not Do_Raise
   is
   begin
      if Do_Raise then
         raise E;
      end if;
      return 2;
   end Fail;
begin
   declare
      Y : Integer := Fail (True);
   begin
      R := Y;
   end;
exception
   when E =>
      R := 2;
end Initializer_Exception;
