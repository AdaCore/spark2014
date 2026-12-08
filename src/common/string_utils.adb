------------------------------------------------------------------------------
--                                                                          --
--                            GNATPROVE COMPONENTS                          --
--                                                                          --
--                         S T R I N G - U T I L S                          --
--                                                                          --
--                                 B o d y                                  --
--                                                                          --
--                     Copyright (C) 2010-2026, AdaCore                     --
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

with Ada.Characters.Handling;
with GNATCOLL.Utils; use GNATCOLL.Utils;
with GNAT.Case_Util;

package body String_Utils
  with SPARK_Mode
is

   ----------------------
   -- Capitalize_First --
   ----------------------

   function Capitalize_First (S : String) return String is
      T : String := S;
   begin
      Capitalize_First (T);
      return T;
   end Capitalize_First;

   procedure Capitalize_First (S : in out String) is
   begin
      S (S'First) := Ada.Characters.Handling.To_Upper (S (S'First));
   end Capitalize_First;

   ---------------------------
   -- Case_Insensitive_Find --
   ---------------------------

   function Case_Insensitive_Find
     (SL : String_Lists.List; Item : String) return String_Lists.Cursor
   with SPARK_Mode => Off
   is
      use String_Lists;
   begin
      for C in SL.Iterate loop
         if Case_Insensitive_Equal (SL (C), Item) then
            return C;
         end if;
      end loop;
      return String_Lists.No_Element;
   end Case_Insensitive_Find;

   ----------------
   -- Hash_Image --
   ----------------

   function Hash_Image (N : Ada.Containers.Hash_Type) return String is
      Result : constant String := Ada.Containers.Hash_Type'Image (N);
   begin
      return Result (Result'First + 1 .. Result'Last);
   end Hash_Image;

   ----------------------
   -- Lower_Case_First --
   ----------------------

   procedure Lower_Case_First (S : in out String) is
   begin
      S (S'First) := Ada.Characters.Handling.To_Lower (S (S'First));
   end Lower_Case_First;

   function Lower_Case_First (S : String) return String is
      T : String := S;
   begin
      Lower_Case_First (T);
      return T;
   end Lower_Case_First;

   ------------------------
   -- Normalize_URI_Path --
   ------------------------

   function Normalize_URI_Path (Path : String) return String
   is [for I in Path'Range => (if Path (I) = '\' then '/' else Path (I))];

   -----------------------
   -- Standard_Ada_Case --
   -----------------------

   function Standard_Ada_Case (S : String) return String is
      T : String := S;
   begin
      pragma
        Warnings
          (GNATprove,
           Off,
           "no Always_Terminates aspect available for ""To_Mixed""",
           Reason => "To_Mixed iterates over the input string's range");
      GNAT.Case_Util.To_Mixed (T);
      pragma
        Warnings
          (GNATprove,
           On,
           "no Always_Terminates aspect available for ""To_Mixed""");
      return T;
   end Standard_Ada_Case;

   -----------
   -- Trimi --
   -----------

   function Trimi (S : String; C : Character) return String is
      R : String (1 .. S'Length)
      with Relaxed_Initialization;
      J : Natural := 0;
   begin
      for Ch of S loop
         if Ch /= C then
            J := J + 1;
            R (J) := Ch;
         end if;
         pragma Loop_Invariant (J <= Ch'Loop_Index - S'First + 1);
         pragma Loop_Invariant (R (1 .. J)'Initialized);
      end loop;
      return R (1 .. J);
   end Trimi;

end String_Utils;
