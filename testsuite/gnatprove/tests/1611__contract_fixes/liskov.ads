package Liskov with SPARK_Mode is
   type Root is tagged record
      F : Integer;
   end record;

   procedure Update (X : in out Root) with
     Contract_Cases => (True => X.F >= 0), -- @STRONGER_POST:FAIL
     Post'Class => X.F = 0;
end Liskov;
