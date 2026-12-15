------------------------------------------------------------------------------
--                                                                          --
--                            GNATPROVE COMPONENTS                          --
--                                                                          --
--                       N A M E D _ S E M A P H O R E S                    --
--                                                                          --
--                                 B o d y                                  --
--                                                                          --
--                     Copyright (C) 2019-2026, AdaCore                     --
--                                                                          --
-- gnatprove is  free  software;  you can redistribute it and/or  modify it --
-- under terms of the  GNU General Public License as published  by the Free --
-- Software  Foundation;  either version 3,  or (at your option)  any later --
-- version.  gnatprove is distributed  in the hope that  it will be useful, --
-- but WITHOUT ANY WARRANTY; without even the implied warranty of  MERCHAN- --
-- TABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public --
-- License for  more details.  You should have  received  a copy of the GNU --
-- General Public License  distributed with  gnatprove;  see file COPYING3. --
-- If not,  go to  http://www.gnu.org/licenses  for a complete  copy of the --
-- license.                                                                 --
--                                                                          --
-- gnatprove is maintained by AdaCore (http://www.adacore.com)              --
--                                                                          --
------------------------------------------------------------------------------

with Interfaces.C; use Interfaces.C;
with System;       use System;

package body Named_Semaphores
  with SPARK_Mode => Off
is

   subtype Error_Code is unsigned_long;

   function Create_Semaphore_C
     (Name : char_array; Init : unsigned; Handle : out Address)
      return Error_Code
   with Import, Convention => C, External_Name => "create_semaphore";

   function Open_Semaphore_C
     (Name : char_array; Handle : out Address) return Error_Code
   with Import, Convention => C, External_Name => "open_semaphore";

   function Close_Semaphore_C (Handle : Address) return Error_Code
   with Import, Convention => C, External_Name => "close_semaphore";

   function Wait_Semaphore_C (Handle : Address) return Error_Code
   with Import, Convention => C, External_Name => "wait_semaphore";

   function Release_Semaphore_C (Handle : Address) return Error_Code
   with Import, Convention => C, External_Name => "release_semaphore";

   function Delete_Semaphore_C
     (Name : char_array; Missing_OK : int) return Error_Code
   with Import, Convention => C, External_Name => "delete_semaphore";

   procedure Error_Message_C
     (Error : Error_Code; Message : out char_array; Size : size_t)
   with Import, Convention => C, External_Name => "semaphore_error_message";

   procedure Check_Error (Operation : String; Error : Error_Code);
   --  Raise Semaphore_Error with the native diagnostic if the call failed

   -----------------
   -- Check_Error --
   -----------------

   procedure Check_Error (Operation : String; Error : Error_Code) is
   begin
      if Error /= 0 then
         declare
            Message : char_array (0 .. 1023);
         begin
            Error_Message_C (Error, Message, Message'Length);
            raise Semaphore_Error
              with
                "failed to " & Operation & " semaphore: " & To_Ada (Message);
         end;
      end if;
   end Check_Error;

   -----------
   -- Close --
   -----------

   procedure Close (S : aliased in out Semaphore) is
   begin
      Check_Error ("close", Close_Semaphore_C (S.Handle));
      S.Handle := Null_Address;
   end Close;

   ------------
   -- Create --
   ------------

   procedure Create
     (Name : String; Init : Natural; S : aliased in out Semaphore)
   is
      Handle : Address;
   begin
      Check_Error
        ("create", Create_Semaphore_C (To_C (Name), unsigned (Init), Handle));
      S.Handle := Handle;
   end Create;

   ------------
   -- Delete --
   ------------

   procedure Delete (Name : String; Missing_OK : Boolean := False) is
   begin
      Check_Error
        ("delete", Delete_Semaphore_C (To_C (Name), Boolean'Pos (Missing_OK)));
   end Delete;

   -------------
   -- Is_Open --
   -------------

   function Is_Open (S : Semaphore) return Boolean
   is (S.Handle /= Null_Address);

   ----------
   -- Open --
   ----------

   procedure Open (Name : String; S : aliased in out Semaphore) is
      Handle : Address;
   begin
      Check_Error ("open", Open_Semaphore_C (To_C (Name), Handle));
      S.Handle := Handle;
   end Open;

   -------------
   -- Release --
   -------------

   procedure Release (S : Semaphore) is
   begin
      Check_Error ("release", Release_Semaphore_C (S.Handle));
   end Release;

   ----------
   -- Wait --
   ----------

   procedure Wait (S : Semaphore) is
   begin
      Check_Error ("wait for", Wait_Semaphore_C (S.Handle));
   end Wait;

end Named_Semaphores;
