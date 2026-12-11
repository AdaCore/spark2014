pragma Overflow_Mode (General => Strict, Assertions => Eliminated);
pragma Extensions_Allowed (All_Extensions);
package body Eliminated with SPARK_Mode is
   procedure Post_Old (X : in out Integer) is
   begin
      X := 0;
   end Post_Old;

   procedure Case_Old (X : in out Integer) is
   begin
      X := 0;
   end Case_Old;

   procedure Case_Plain (X : Integer) is
   begin
      null;
   end Case_Plain;

   procedure Case_Guard (X : Integer) is
   begin
      null;
   end Case_Guard;

   procedure Loop_Unrolled (X : in out Integer) is
   begin
      for I in 1 .. 1 loop
         X := 0;
         pragma Assert (Boolean'(X + 1 > X)'Loop_Entry);
      end loop;
   end Loop_Unrolled;

   procedure Loop_Prefix (X : in out Natural) is
   begin
      while X > 0 loop
         X := 0;
         pragma Loop_Invariant (Boolean'(X + 1 > X)'Loop_Entry);
      end loop;
   end Loop_Prefix;

   procedure Loop_Outside (X : in out Integer) is
   begin
      for I in 1 .. 1 loop
         X := 0;
         pragma Assert (X'Loop_Entry + 1 > X'Loop_Entry);
      end loop;
   end Loop_Outside;

   procedure Mixed_At (X : in out Integer; R : out Boolean) is
   begin
      <<L>>
      X := 0;
      pragma Assert (Boolean'(X + 1 > X)'At (L));
      R := Boolean'(X + 1 > X)'At (L); --@OVERFLOW_CHECK:FAIL
   end Mixed_At;

   procedure Constant_At (X : Integer) is
   begin
      <<L>>
      null;
      pragma Assert (Boolean'(X + 1 > X)'At (L));
   end Constant_At;
end Eliminated;
