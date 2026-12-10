procedure Constant_Borrower with SPARK_Mode is
   X : aliased Integer := 0;
begin
   declare
      B : constant not null access Integer := X'Access;

      procedure Write with
        Global => (In_Out => B),
        Post => B.all = 1;

      procedure Write is
      begin
         B.all := 1;
      end Write;
   begin
      Write;
   end;

   --  The call changes the designated value but preserves the prediction
   --  connecting the constant borrower to X at the end of the borrow.
   pragma Assert (X = 1); -- @ASSERT:PASS
   pragma Assert (X = 0); -- @ASSERT:FAIL
end Constant_Borrower;
