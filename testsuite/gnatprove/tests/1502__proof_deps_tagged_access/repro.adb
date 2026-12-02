with Database; use Database;

package body Repro with SPARK_Mode is
   procedure Select_Company_IO is
      DB_State : Connection;
   begin
      if not Success (DB_State) then
         null;
      end if;
   end Select_Company_IO;
end Repro;
