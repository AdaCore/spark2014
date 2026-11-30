procedure Main with SPARK_Mode is

   package Nested is
      type My_Rec (D : Boolean) is private;
   private
      type My_Rec (D : Boolean) is record
         X, Y : Integer;
      end record with Predicate => X /= Y;
   end Nested;
   use Nested;

   X : My_Rec (False);
begin
   null;
end Main;
