procedure Modular_Aggr with SPARK_Mode is
   type Number is mod 3;

   procedure Check (Lower, Upper, Value : Number) with
     Pre => Lower <= Value and Value <= Upper
   is
      subtype Component is Number range Lower .. Upper;
      type Arr is array (1 .. 1) of Component;
      function First (A : Arr) return Number is (A (1));
   begin
      --  The call below supplies a valid aggregate whose first element is 1.
      --  This assertion must remain unproved: the aggregate axiom must not
      --  equate a component's representation to a value outside Number.
      pragma Assert (First (Arr'(1 => Value)) /= 1); -- @ASSERT:FAIL
   end Check;
begin
   Check (0, 2, 1);
end Modular_Aggr;
