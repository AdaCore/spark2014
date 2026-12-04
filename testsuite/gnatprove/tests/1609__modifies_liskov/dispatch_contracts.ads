package Dispatch_Contracts with SPARK_Mode is
   type T is tagged record
      F : Integer;
   end record;

   function Read (X : T) return Integer with
     Side_Effects, Post => Read'Result = 42;
   function Volatile_Read (X : T) return Integer with
     Volatile_Function, Post => Volatile_Read'Result = 42;
   function Pure_Read (X : T) return Integer with
     Post => Pure_Read'Result = 42;
   function Classwide_Read (X : T) return Integer with
     Side_Effects, Post'Class => Classwide_Read'Result = 42;

   procedure Write (X : in out T) with Post => True;
   function Refined_Read (X : T) return Integer with Post => True;

   procedure Check_Refinement;

   --  Report the limitation on a primitive even without any calls
   function Uncalled_Read (X : T) return Integer with
     Side_Effects, Contract_Cases => (True => Uncalled_Read'Result = 42);

   Count : Integer := 0;

   --  Each function gets one general warning, including without a Post
   function Modifies_Only (X : T) return Integer with
     Side_Effects, Global => (In_Out => Count), Modifies => Count;
   function Refined_Only (X : T) return Integer with Side_Effects;
   function Combined (X : T) return Integer with
     Side_Effects, Global => (In_Out => Count), Modifies => Count,
     Post => True;
end Dispatch_Contracts;
