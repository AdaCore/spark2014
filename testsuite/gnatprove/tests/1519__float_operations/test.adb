procedure Test (X, Y : Float; Result : out Float) with SPARK_Mode is
begin
   Result := X / Y + X ** 4;
end Test;
