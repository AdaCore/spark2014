package body Protected_Read with SPARK_Mode is
   protected body Counter is
      function Read return Integer is (X);
   end Counter;

   procedure Test is
   begin
      loop
         declare
            C : constant Integer := Counter.Read;

         begin
            pragma Loop_Invariant (True);
            exit;
         end;
      end loop;
   end Test;
end Protected_Read;
