procedure Indirect_Call
with SPARK_Mode
is
   type Func is not null access function (I : Integer) return Integer;

   function Read (I : Integer) return Integer
   is (I);

   F : Func := Read'Access;
begin
   loop
      declare
         C : constant Integer := F.all (1);

      begin
         pragma Loop_Invariant (True);
         pragma Assert (C = F.all (1)); --@ASSERT:PASS
         exit;
      end;
   end loop;
end Indirect_Call;
