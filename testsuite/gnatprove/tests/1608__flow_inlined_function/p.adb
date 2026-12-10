package body P with SPARK_Mode is
   function Read_V return Integer is
   begin
      return V;
   end Read_V;
begin
   W := Read_V; --  @GLOBAL:CHECK
end P;
