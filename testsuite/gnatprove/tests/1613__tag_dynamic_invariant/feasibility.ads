package Feasibility with SPARK_Mode is
   type Root is abstract tagged null record;

   function Make return Root is abstract; -- @FEASIBLE_POST:PASS

   function Copy (X : Root) return Root'Class is abstract -- @FEASIBLE_POST:PASS
     with Post'Class => True;

   function Impossible (X : Root) return Root'Class is abstract -- @FEASIBLE_POST:FAIL
     with Post'Class => False;

   type Child is abstract new Root with null record;

   overriding function Make return Child is abstract; -- @FEASIBLE_POST:PASS

   type Isolated is abstract tagged null record;

   function Make return Isolated is abstract; -- @FEASIBLE_POST:PASS
end Feasibility;
