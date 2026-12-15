/*****************************************************************************
 *                                                                           *
 *                            GNATPROVE COMPONENTS                           *
 *                                                                           *
 *                           S E M A P H O R E S _ C                         *
 *                                                                           *
 *                            C Implementation file                          *
 *                                                                           *
 *                      Copyright (C) 2019-2026, AdaCore                     *
 *                                                                           *
 * gnatprove is  free  software;  you can redistribute it and/or  modify it  *
 * under terms of the  GNU General Public License as published  by the Free  *
 * Software  Foundation;  either version 3,  or (at your option)  any later  *
 * version.  gnatprove is distributed  in the hope that  it will be useful,  *
 * but WITHOUT ANY WARRANTY; without even the implied warranty of  MERCHAN-  *
 * TABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public  *
 * License for  more details.  You should have  received  a copy of the GNU  *
 * General Public License  distributed with  gnatprove;  see file COPYING3.  *
 * If not,  go to  http://www.gnu.org/licenses  for a complete  copy of the  *
 * license.                                                                  *
 *                                                                           *
 * gnatprove is maintained by AdaCore (http://www.adacore.com)               *
 *                                                                           *
 *****************************************************************************/

/* The operations return zero on success and a native error code on failure. */

#include <stdio.h>

#ifndef _WIN32

#include <errno.h>
#include <fcntl.h>
#include <semaphore.h>
#include <string.h>

unsigned long create_semaphore (const char *name, unsigned int init, void **s) {
  sem_t* r = sem_open (name, O_CREAT | O_EXCL, 0600, init);
  if (r == SEM_FAILED) {
    *s = NULL;
    return errno;
  }
  *s = r;
  return 0;
}

unsigned long open_semaphore (const char *name, void **s) {
  sem_t* r = sem_open (name, 0);
  if (r == SEM_FAILED) {
    *s = NULL;
    return errno;
  }
  *s = r;
  return 0;
}

unsigned long close_semaphore (void *s) {
  return sem_close(s) == -1 ? errno : 0;
}

unsigned long wait_semaphore (void *s) {
  return sem_wait(s) == -1 ? errno : 0;
}

unsigned long release_semaphore (void *s) {
  return sem_post(s) == -1 ? errno : 0;
}

unsigned long delete_semaphore (const char *name, int missing_ok) {
  if (sem_unlink(name) == -1)
    return missing_ok && errno == ENOENT ? 0 : errno;
  return 0;
}

void semaphore_error_message (unsigned long error, char *message, size_t size) {
  snprintf(message, size, "%s", strerror((int) error));
}

#else

#include <windows.h>

unsigned long create_semaphore (const char *name, unsigned int init, void **s) {
  *s = CreateSemaphore(NULL, init, init, name);
  return *s == NULL ? GetLastError() : 0;
}

unsigned long open_semaphore (const char *name, void **s) {
  *s = OpenSemaphore(SEMAPHORE_ALL_ACCESS, FALSE, name);
  return *s == NULL ? GetLastError() : 0;
}

unsigned long close_semaphore (void *s) {
  return CloseHandle(s) ? 0 : GetLastError();
}

unsigned long wait_semaphore (void *s) {
  DWORD waitresult = WaitForSingleObject(s, INFINITE);
  if (waitresult == WAIT_OBJECT_0)
    return 0;
  if (waitresult == WAIT_FAILED)
    return GetLastError();
  return ERROR_GEN_FAILURE;
}

unsigned long release_semaphore (void *s) {
  return ReleaseSemaphore(s, 1, NULL) ? 0 : GetLastError();
}

unsigned long delete_semaphore (const char *name, int missing_ok) {
  //  Windows removes semaphores when the last handle is closed.
  (void) name;
  (void) missing_ok;
  return 0;
}

void semaphore_error_message (unsigned long error, char *message, size_t size) {
  DWORD length = FormatMessageA(FORMAT_MESSAGE_FROM_SYSTEM
                                | FORMAT_MESSAGE_IGNORE_INSERTS,
                                NULL, error, 0, message, (DWORD) size, NULL);
  if (length == 0) {
    snprintf(message, size, "Windows error %lu", error);
  } else {
    //  The system message usually ends in a newline.
    while (length > 0 && (message[length - 1] == '\r'
                          || message[length - 1] == '\n'))
      message[--length] = '\0';
  }
}

#endif
