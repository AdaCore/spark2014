procedure Guarded_Function with SPARK_Mode is
   X : Integer := 0;

   function Read return Integer with Post => Read'Result = X;

   function Read return Integer is (X);
begin
   loop
      declare
         C : constant Integer := Read;

      begin
         pragma Loop_Invariant (True);
         pragma Assert (C = X); --@ASSERT:PASS
         exit;
      end;
   end loop;
end Guarded_Function;
