pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);

package Protected_Read with SPARK_Mode is
   protected Counter is
      function Read return Integer;
   private
      X : Integer := 0;
   end Counter;

   procedure Test;
end Protected_Read;
