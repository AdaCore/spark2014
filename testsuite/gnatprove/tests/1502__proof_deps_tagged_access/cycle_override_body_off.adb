procedure Cycle_Override_Body_Off with SPARK_Mode is
   --  The overriding body is off; its contract still closes the proof cycle.
   package Par is
      type Parent is tagged null record;
      function F (V : Parent) return Boolean;
   end Par;

   package body Par is
      function F (V : Parent) return Boolean is (True);
   end Par;
   use Par;

   function Foo (V : Parent'Class) return Boolean with Post => False;

   package Chi is
      type Child is new Parent with null record;
      overriding
      function F (V : Child) return Boolean with
        Post => Foo (Parent'(null record));
   end Chi;

   package body Chi with SPARK_Mode => Off is
      function F (V : Child) return Boolean is (True);
   end Chi;

   function Foo (V : Parent'Class) return Boolean is
   begin
      return F (V);
   end Foo;
begin
   null;
end Cycle_Override_Body_Off;
