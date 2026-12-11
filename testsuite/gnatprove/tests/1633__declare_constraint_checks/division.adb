procedure Division (X : Natural) with SPARK_Mode is
   type Bits is array (Integer range <>) of Boolean;
begin
   pragma Assert
     ((declare C : constant Bits (1 .. 1 / X) := (others => True); --@DIVISION_CHECK:FAIL
       begin C'Length >= 0));
end Division;
