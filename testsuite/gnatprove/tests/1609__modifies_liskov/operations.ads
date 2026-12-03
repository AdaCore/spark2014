package Operations with SPARK_Mode, Elaborate_Body is
   type Root is tagged record
      F, G : Integer;
   end record;

   --  Modifies cannot supply the preservation fact for the Liskov check

   procedure Specific_Post (X : in out Root) with
     Modifies => X.F,
     Post => X.F = 0, -- Modifies ignored in the Liskov check
     Post'Class => X.G = X'Old.G;

   procedure Cases (X : in out Root) with
     Modifies => X.F,
     Contract_Cases => (True => X.F = 0),
     Post'Class => X.F = 0;

   --  No specific-to-classwide postcondition check in these two cases

   procedure No_Specific_Post (X : in out Root) with
     Modifies => X.F,
     Post'Class => X.G = X'Old.G;

   procedure No_Classwide_Post (X : in out Root) with
     Modifies => X.F,
     Post => X.F = 0;

   --  No limitation diagnostic without a Modifies aspect

   procedure No_Modifies (X : in out Root) with
     Post => X.F = 0, -- @STRONGER_POST:PASS
     Post'Class => X.F = 0;

   type Child is new Root with null record;

   --  The classwide postcondition can also be inherited

   overriding procedure Specific_Post (X : in out Child) with
     Modifies => X.F,
     Post => X.F = 0; -- Modifies ignored in the Liskov check
end Operations;
