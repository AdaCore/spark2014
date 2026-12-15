pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);

package Entry_Case
  with SPARK_Mode
is
   protected type PO is
      entry Run (X : out Integer);
   end PO;
end Entry_Case;
