procedure Overlay_Effect with SPARK_Mode is
   X : aliased Integer := 0;
   function F (Y : in out Integer) return Integer
     with Side_Effects, Global => null;
   function F (Y : in out Integer) return Integer is
   begin
      Y := Y + 1;
      return Y;
   end F;
   Y : Integer := 0;
   T : Integer := F (Y) with Address => X'Address;
begin
   null;
end Overlay_Effect;
