procedure Main with SPARK_Mode is
   type Int_Acc is access constant Integer;

   type Rec is record
      Link : aliased Int_Acc;
   end record;
   pragma Convention (C_Pass_By_Copy, Rec);

   function Get (X : Rec) return not null access constant Int_Acc
     with Pre => X.Link = null,
          Post => Get'Result.all = null;

   function Get (X : Rec) return not null access constant Int_Acc is
      P : access constant Int_Acc := X.Link'Access;
   begin
      return P; --@ACCESSIBILITY_CHECK:FAIL
   end Get;

   X : Rec := (Link => null);
   P : access constant Int_Acc := Get (X);
begin
   pragma Assert (P.all = null);
end Main;
