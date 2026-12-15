with Ada.Unchecked_Deallocation;

package body Initializer_Exit
  with SPARK_Mode
is
   type Int_Acc is access Integer;
   procedure Free is new Ada.Unchecked_Deallocation (Integer, Int_Acc);

   procedure Quit
   with Import, Always_Terminates, Global => null, Post => False, Program_Exit;

   function May_Exit (Stop : Boolean) return Integer
   with
     Side_Effects,
     Always_Terminates,
     Global       => (Output => Status),
     Post         => Status = 2 and May_Exit'Result = 3,
     Program_Exit => Stop and Status = 1,
     Exit_Cases   => (Stop => Program_Exit, others => Normal_Return)
   is
   begin
      if Stop then
         Status := 1;
         Quit;
      end if;
      Status := 2;
      return 3;
   end May_Exit;

   function Finish (Value : Integer) return Integer
   with
     Side_Effects,
     Global => (In_Out => Status),
     Pre    => Value = 3 and Status = 2,
     Post   => Finish'Result = 4 and Status = 4
   is
   begin
      Status := Status + 2;
      return Value + 1;
   end Finish;

   procedure In_Subprogram (Stop : Boolean; R : out Integer) is
      Value      : Integer := May_Exit (Stop);
      Next_Value : Integer := Finish (Value);
   begin
      R := Next_Value;
   end In_Subprogram;

   procedure In_Block (Stop : Boolean; R : out Integer) is
   begin
      declare
         --  Free the allocation only if the initializer returns.

         Buffer : Int_Acc := new Integer'(0);
         Value  : Integer := May_Exit (Stop);
      begin
         Free (Buffer);
         R := Value;
      end;
   end In_Block;

   procedure Normal_Only (R : out Integer) is
      Value : Integer := May_Exit (False); --  @UNEXPECTED_PROGRAM_EXIT:PASS
   begin
      R := Value;
   end Normal_Only;

   procedure Unexpected_Exit (R : out Integer) is
      Value : Integer := May_Exit (True); --  @UNEXPECTED_PROGRAM_EXIT:FAIL
   begin
      R := Value;
   end Unexpected_Exit;

   procedure Wrong_Exit_State (Stop : Boolean; R : out Integer) is
   begin
      declare
         Value : Integer := May_Exit (Stop);
      begin
         R := Value;
      end;
   end Wrong_Exit_State;
end Initializer_Exit;
