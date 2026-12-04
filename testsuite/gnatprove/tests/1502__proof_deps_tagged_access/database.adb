package body Database is
   function Success (DB : access Connection_Record) return Boolean is
   begin
      return DB /= null;
   end Success;
end Database;
