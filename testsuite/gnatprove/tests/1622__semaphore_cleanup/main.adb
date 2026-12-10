procedure Main (X : in out Natural)
with SPARK_Mode, Pre => X < Natural'Last, Post => X = X'Old + 1
is
begin
   X := X + 1;
end Main;
