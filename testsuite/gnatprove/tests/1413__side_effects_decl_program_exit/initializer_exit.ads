package Initializer_Exit
  with SPARK_Mode
is
   Status : Integer := 0;

   procedure In_Subprogram (Stop : Boolean; R : out Integer)
   with
     Post         => Status = 4 and R = 4,
     Program_Exit => Stop and Status = 1,
     Exit_Cases   => (Stop => Program_Exit, others => Normal_Return);

   procedure In_Block (Stop : Boolean; R : out Integer)
   with Post => Status = 2 and R = 3, Program_Exit => Stop and Status = 1;

   procedure Normal_Only (R : out Integer)
   with Post => Status = 2 and R = 3;

   procedure Unexpected_Exit (R : out Integer);

   procedure Wrong_Exit_State (Stop : Boolean; R : out Integer)
   with
     Post         => Status = 2 and R = 3,
     Program_Exit => Status = 2; --  @PROGRAM_EXIT_POST:FAIL
end Initializer_Exit;
