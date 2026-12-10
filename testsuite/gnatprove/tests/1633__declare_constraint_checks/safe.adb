procedure Safe (N : Positive) with SPARK_Mode is
begin
   pragma Assert
     ((declare
          Last : constant Positive := N;
          A : constant String (1 .. N) := (others => ' ');
       begin
          A'First = 1 and then A'Last = Last and then A (Last) = ' '));

   pragma Assert
     (N = 1
      or else
        (declare C : constant Integer range 0 .. 10 / (N - 1) := 0;
         begin C = 0));
end Safe;
