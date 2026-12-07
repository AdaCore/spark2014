package Reclaim with SPARK_Mode is
   type Int_Ptr is access Integer;
   type R is record
      F : Int_Ptr;
      G : Integer;
   end record;

   --  The update of another part of the borrowed object during the borrow
   --  must be visible in dependencies after the borrow ends.

   procedure Deref_OK (X : not null access R; Y : Integer)
   with Global => null, Depends => (X => (X, Y));

   procedure Deref_Bad (X : not null access R; Y : Integer)
   with Global => null, Depends => (X => X, null => Y);
end Reclaim;
