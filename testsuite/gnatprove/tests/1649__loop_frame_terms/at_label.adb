pragma Extensions_Allowed (All_Extensions);

procedure At_Label with SPARK_Mode is
   X : Integer := 0;
begin
   loop
      <<Capture>>
      declare
         C : constant Integer := X'At (Capture);

      begin
         pragma Loop_Invariant (True);
         exit;
      end;
   end loop;
end At_Label;
