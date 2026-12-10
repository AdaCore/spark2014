package Database is
   type Description_Record is abstract tagged null record;
   type Connection_Record
     (Descr : access Description_Record'Class;
      Always_Use_Transactions : Boolean) is abstract tagged private;
   type Connection is access all Connection_Record'Class;
   function Success (DB : access Connection_Record) return Boolean;
private
   type Connection_Record
     (Descr : access Description_Record'Class;
      Always_Use_Transactions : Boolean) is abstract tagged null record;
end Database;
