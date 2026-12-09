procedure Exit_Cases_Named (R : out Integer) with SPARK_Mode, Post => R = 2 is
   E : exception;
   function Fail (Do_Raise : Boolean) return Integer
   with
     Side_Effects,
     Exit_Cases =>
       (Do_Raise => (Exception_Raised => E), others => Normal_Return)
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
end Exit_Cases_Named;
