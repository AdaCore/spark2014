package body Operations with SPARK_Mode is
   procedure Specific_Post (X : in out Root) is
   begin
      X.F := 0;
   end Specific_Post;

   procedure Cases (X : in out Root) is
   begin
      X.F := 0;
   end Cases;

   procedure No_Specific_Post (X : in out Root) is
   begin
      X.F := 0;
   end No_Specific_Post;

   procedure No_Classwide_Post (X : in out Root) is
   begin
      X.F := 0;
   end No_Classwide_Post;

   procedure No_Modifies (X : in out Root) is
   begin
      X.F := 0;
   end No_Modifies;

   procedure Specific_Post (X : in out Child) is
   begin
      X.F := 0;
   end Specific_Post;
end Operations;
