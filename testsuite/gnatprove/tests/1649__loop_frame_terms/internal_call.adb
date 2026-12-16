package body Internal_Call with SPARK_Mode is
   protected body Counter is
      function Read return Natural is (X);

      procedure Check is
      begin
         while X = 0 loop
            declare
               C : constant Natural := Read;

            begin
               pragma Loop_Invariant (True);
               pragma Assert (C = X); --@ASSERT:PASS
               exit;
            end;
         end loop;
      end Check;
   end Counter;
end Internal_Call;
