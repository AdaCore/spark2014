pragma Overflow_Mode (General => Eliminated, Assertions => Strict);
package body Strict with SPARK_Mode is
   procedure DIC_At_Use (X : Integer) is
      package P is
         type T is private with Default_Initial_Condition => X + 1 > X; --@OVERFLOW_CHECK:FAIL
      private
         type T is null record;
      end P;
      A : P.T;
   begin
      null;
   end DIC_At_Use;
end Strict;
