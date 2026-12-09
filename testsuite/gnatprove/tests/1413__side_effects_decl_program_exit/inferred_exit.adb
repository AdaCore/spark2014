procedure Inferred_Exit (Stop : Boolean; R : out Integer)
with
  SPARK_Mode,
  Exit_Cases => (Stop => Program_Exit, others => Normal_Return),
  Post       => R = 3
is
   function May_Exit (B : Boolean) return Integer
   with
     Import,
     Side_Effects,
     Always_Terminates,
     Global     => null,
     Post       => May_Exit'Result = 3,
     Exit_Cases => (B => Program_Exit, others => Normal_Return);
   Value : Integer := May_Exit (Stop);
begin
   R := Value;
end Inferred_Exit;
