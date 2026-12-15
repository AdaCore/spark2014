------------------------------------------------------------------------------
--                                                                          --
--                            GNATPROVE COMPONENTS                          --
--                                                                          --
--                       N A M E D _ S E M A P H O R E S                    --
--                                                                          --
--                                 S p e c                                  --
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

private with System;

package Named_Semaphores
  with SPARK_Mode, Abstract_State => (OS_Semaphores with External)
is

   --  (Quite) Thin Ada binding for named semaphores, that works on Linux and
   --  Windows. See also sem_overview(7) and the documentation of Semaphore
   --  Objects of Windows.

   --  The objective is to limit the access to some resource to at most N
   --  clients (e.g. processes). To this end, the user can create a semaphore
   --  with a fixed name using Create and the initial value N. This semaphore
   --  can then be opened additionally in other processes using the same fixed
   --  name.

   --  Whenever the processes want to access the resource, they call Wait. If
   --  the current value of the semaphore is greater than 0, Wait decrements
   --  this value and returns. After finishing with the resource, the processes
   --  call Release, which increments the value of the semaphore again.

   --  If upon calling Wait, the semaphore value is 0, the process waits (=
   --  Wait does not return) until it becomes non-zero. If several processes
   --  are waiting, only one will continue, chosen randomly.

   --  There is one difference between Linux and Windows for this
   --  implementation. On Linux, a named semaphore must be explicitly deleted
   --  using Delete. (However, the semaphore stays active until all processes
   --  have closed it). On Windows, the semaphore is destroyed automatically
   --  when all processes have closed it and a manual delete operation is not
   --  provided. If you want to achieve the same behavior on both systems, make
   --  sure that at least one process keeps the semaphore opened for as long as
   --  you need it, and call Delete at the end.

   type Semaphore is limited private
   with
     Default_Initial_Condition => not Is_Open (Semaphore),
     Annotate                  => (GNATprove, Ownership, "Needs_Reclamation");

   function Is_Open (S : Semaphore) return Boolean
   with
     Global   => null,
     Annotate => (GNATprove, Ownership, "Needs_Reclamation");
   --  Whether S holds a handle that still needs to be closed

   Semaphore_Error : exception;
   --  Each operation raises Semaphore_Error on an operating system failure.
   --  Exception_Message describes the operation and the error.

   procedure Create
     (Name : String; Init : Natural; S : aliased in out Semaphore)
   with
     Global            => (In_Out => OS_Semaphores),
     Pre               => not Is_Open (S),
     Post              => Is_Open (S),
     Exceptional_Cases => (Semaphore_Error => not Is_Open (S));
   --  Creates a semaphore with the given name and the initial value Init
   --  in the semaphore namespace. The semaphore can be used directly in the
   --  same process using Wait, Release or Close, or it can be opened via Open
   --  in other processes.

   procedure Open (Name : String; S : aliased in out Semaphore)
   with
     Global            => (In_Out => OS_Semaphores),
     Pre               => not Is_Open (S),
     Post              => Is_Open (S),
     Exceptional_Cases => (Semaphore_Error => not Is_Open (S));
   --  Open a semaphore that already has been created previously using Create

   procedure Close (S : aliased in out Semaphore)
   with
     Global            => (In_Out => OS_Semaphores),
     Pre               => Is_Open (S),
     Post              => not Is_Open (S),
     Exceptional_Cases => (Semaphore_Error => Is_Open (S));
   --  Close the handle on the semaphore. On failure, S retains the handle.

   procedure Wait (S : Semaphore)
   with
     Global            => (In_Out => OS_Semaphores),
     Pre               => Is_Open (S),
     Exceptional_Cases => (Semaphore_Error => True),
     Always_Terminates => False;
   --  Block until the value of the semaphore is larger than 0, then decrease
   --  the value of the semaphore by 1 and return.

   procedure Release (S : Semaphore)
   with
     Global            => (In_Out => OS_Semaphores),
     Pre               => Is_Open (S),
     Exceptional_Cases => (Semaphore_Error => True);
   --  Increase the value of the semaphore by 1

   procedure Delete (Name : String; Missing_OK : Boolean := False)
   with
     Global            => (In_Out => OS_Semaphores),
     Exceptional_Cases => (Semaphore_Error => True);
   --  Deletes the name of the semaphore from the semaphore namespace. The
   --  semaphore remains alive until all processes have closed it. If
   --  Missing_OK is True, an absent name counts as success. This procedure
   --  is a no-op on Windows.

private

   pragma SPARK_Mode (Off);

   type Semaphore is limited record
      Handle : System.Address := System.Null_Address;
   end record;

end Named_Semaphores;
