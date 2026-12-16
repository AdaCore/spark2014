pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);

package Internal_Call with SPARK_Mode is
   protected Counter is
      procedure Check;
   private
      X : Natural := 0;
      function Read return Natural;
   end Counter;
end Internal_Call;
