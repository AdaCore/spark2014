pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);

package body Entry_Case
  with SPARK_Mode
is
   function Set_One (Y : out Integer) return Integer
   with Side_Effects, Post => Y = 1 and Set_One'Result = 2
   is
   begin
      Y := 1;
      return 2;
   end Set_One;
   protected body PO is
      entry Run (X : out Integer) when True is
         Y : constant Integer := Set_One (X);
      begin
         pragma Assert (X = 1 and Y = 2);
      end Run;
   end PO;
end Entry_Case;
