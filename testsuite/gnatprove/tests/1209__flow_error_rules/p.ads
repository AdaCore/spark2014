package P with SPARK_Mode, Abstract_State => State is
   V : Integer := 3;
   procedure Foo;
private
   A : constant Integer := V;
   B : constant Integer := V with Part_Of => State;
end P;
