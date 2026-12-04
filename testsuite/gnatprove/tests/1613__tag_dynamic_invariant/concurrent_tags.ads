pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);
package Concurrent_Tags with SPARK_Mode is
   type I is protected interface;
   protected type P is new I with
      procedure Op;
   end P;
   X : P;
end Concurrent_Tags;
