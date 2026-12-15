procedure Test with SPARK_Mode is
   package P is
      type Values is array (1 .. 3) of Integer;

      type Root is abstract tagged null record;

      function Make (X : Root) return Values is abstract
      with Post'Class => Make'Result (1) = 0;
   end P;
begin
   null;
end Test;
