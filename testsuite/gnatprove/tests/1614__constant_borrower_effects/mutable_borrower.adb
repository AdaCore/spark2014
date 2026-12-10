procedure Mutable_Borrower with SPARK_Mode is
   type Cell;
   type Ptr is access Cell;
   type Cell is record
      V : Integer;
      Next : Ptr;
   end record;

   procedure Check (X : not null access Cell) with
     Pre => X.V = 0 and then X.Next /= null;

   procedure Check (X : not null access Cell) is
   begin
      declare
         B : not null access Cell := X;

         procedure Advance with
           Global => (In_Out => B),
           Pre => B.Next /= null,
           Post => B.V = 1;

         procedure Advance is
         begin
            B := B.Next;
            B.V := 1;
         end Advance;
      begin
         Advance;
         pragma Assert (B.V = 1); -- @ASSERT:PASS
      end;

      --  The callee reborrows B and changes the next cell, not X itself.
      --  Preserving B's prediction across the call would incorrectly link
      --  the next cell's final value to X at the end of the borrow.
      pragma Assert (X.V = 1); -- @ASSERT:FAIL
   end Check;
begin
   null;
end Mutable_Borrower;
