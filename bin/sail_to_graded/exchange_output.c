#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>

/* Exit 3 lets the driver use its recoverable rename sequence on a
 * filesystem that does not support exchanging names. */
int main(int argc, char *argv[]) {
  if (argc != 3) {
    fprintf(stderr, "usage: exchange_output STAGED OUTPUT\n");
    return EXIT_FAILURE;
  }

#if defined(__APPLE__)
  int exchanged = renamex_np(argv[1], argv[2], RENAME_SWAP);
#elif defined(__linux__)
  int exchanged = renameat2(AT_FDCWD, argv[1], AT_FDCWD, argv[2], RENAME_EXCHANGE);
#else
  (void)argv;
  int exchanged = -1;
  errno = ENOSYS;
#endif

  if (exchanged == 0) return EXIT_SUCCESS;
  if (errno == ENOSYS || errno == ENOTSUP || errno == EOPNOTSUPP || errno == EINVAL) return 3;
  perror("exchange_output");
  return EXIT_FAILURE;
}
