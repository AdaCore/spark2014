package body Reclaim with SPARK_Mode is

   procedure Deref_OK (X : not null access R; Y : Integer) is
      B : access Integer := X.F;
   begin
      X.G := Y;
      if B /= null then
         B.all := 1;
      end if;
   end Deref_OK;

   procedure Deref_Bad (X : not null access R; Y : Integer) is
      B : access Integer := X.F;
   begin
      X.G := Y;
      if B /= null then
         B.all := 1;
      end if;
   end Deref_Bad;

end Reclaim;
