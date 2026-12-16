package body Volatile_Read with SPARK_Mode is
   procedure Test is
   begin
      loop
         declare
            C : constant Integer := X;

         begin
            pragma Loop_Invariant (True);
            pragma Assert (C >= Integer'First);
            exit;
         end;
      end loop;
   end Test;
end Volatile_Read;
