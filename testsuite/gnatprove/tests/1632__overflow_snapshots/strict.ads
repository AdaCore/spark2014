pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
pragma Extensions_Allowed (All_Extensions);
package Strict with SPARK_Mode is
   procedure Post_Old (X : in out Integer) with
     Global => null, Post => Boolean'(X + 1 > X)'Old; --@OVERFLOW_CHECK:FAIL
   procedure Case_Old (X : in out Integer) with
     Global => null,
     Contract_Cases => (True => Boolean'(X + 1 > X)'Old); --@OVERFLOW_CHECK:FAIL
   procedure Case_Plain (X : Integer) with
     Global => null, Contract_Cases => (True => X + 1 > X); --@OVERFLOW_CHECK:FAIL
   procedure Case_Guard (X : Integer) with
     Global => null,
     Contract_Cases => (X + 1 > X => True, others => True); --@OVERFLOW_CHECK:FAIL
   procedure Loop_Unrolled (X : in out Integer) with Global => null;
   procedure Loop_Prefix (X : in out Natural) with Global => null;
   procedure Loop_Outside (X : in out Integer) with Global => null;
   procedure Mixed_At (X : in out Integer; R : out Boolean) with Global => null;
   procedure Constant_At (X : Integer) with Global => null;
   function Ordinary (X : Integer) return Boolean is (X + 1 > X);
end Strict;
