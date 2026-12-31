#include <unistd.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <sys/wait.h>
#include <errno.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <poll.h>

static char* read_all(int fd) {
  size_t cap = 4096, len = 0;
  char *buf = (char*) malloc(cap);
  if (!buf) return NULL;
  ssize_t n;
  while ((n = read(fd, buf + len, cap - len - 1)) > 0) {
    len += (size_t)n;
    if (len + 1 >= cap) {
      cap *= 2;
      char *nb = (char*) realloc(buf, cap);
      if (!nb) { free(buf); return NULL; }
      buf = nb;
    }
  }
  buf[len] = '\0';
  return buf;
}

/* Fork the binary cmd, pass --result-fd <write_fd> to it, drain the pipe
   concurrently while the child runs, then waitpid.  Returns a malloc'd
   NUL-terminated result string.  Caller must free via lm_free_str. */
char* lm_run_with_result(const char *cmd) {
  int fds[2];
  if (pipe(fds) < 0) return NULL;
  int read_fd = fds[0], write_fd = fds[1];

  char full_cmd[8192];
  snprintf(full_cmd, sizeof(full_cmd), "%s --result-fd %d", cmd, write_fd);

  pid_t pid = fork();
  if (pid < 0) { close(read_fd); close(write_fd); return NULL; }
  if (pid == 0) {
    close(read_fd);
    execl("/bin/sh", "sh", "-c", full_cmd, NULL);
    _exit(1);
  }

  close(write_fd);
  char *result = read_all(read_fd);
  close(read_fd);
  waitpid(pid, NULL, 0);
  return result;
}

void lm_free_str(char *p) { free(p); }

/* Run a program with an argument vector, no shell, the standard streams inherited, and
   wait for it. `packed` holds the program and its arguments with the unit separator
   (0x1f) between them. Returns the exit status, 128 + the signal that ended the child,
   127 when the program could not be started, -1 when no child could be made. */
int lm_run_vector(const char *packed) {
  char *copy = strdup(packed);
  if (!copy) return -1;
  size_t n = 1;
  for (char *p = copy; *p; p++) if (*p == 0x1f) n++;
  char **argv = (char**) calloc(n + 1, sizeof(char*));
  if (!argv) { free(copy); return -1; }
  size_t i = 0;
  argv[i++] = copy;
  for (char *p = copy; *p; p++) if (*p == 0x1f) { *p = 0; argv[i++] = p + 1; }
  argv[i] = NULL;
  fflush(NULL);
  pid_t pid = fork();
  if (pid < 0) { free(argv); free(copy); return -1; }
  if (pid == 0) {
    execvp(argv[0], argv);
    _exit(127);
  }
  int status = 0;
  int waited;
  while ((waited = waitpid(pid, &status, 0)) < 0 && errno == EINTR) { }
  free(argv); free(copy);
  if (waited < 0) return -1;
  if (WIFEXITED(status)) return WEXITSTATUS(status);
  if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
  return -1;
}

/* The permission bits of a file (the low nine bits of its mode), -1 when it cannot be
   looked at. */
int lm_file_mode(const char *path) {
  struct stat st;
  if (stat(path, &st) != 0) return -1;
  return (int) (st.st_mode & 0777);
}

/* 1 when the descriptor is a terminal, else 0. */
int lm_is_terminal(int fd) {
  return isatty(fd) ? 1 : 0;
}

/* The standard input, read to its end, as a file: made new and for its owner alone, the
   bytes as they come. 0, or -1 when the file could not be made or written. */
int lm_save_input(const char *path) {
  int out = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
  if (out < 0) return -1;
  char buf[4096];
  ssize_t n;
  int ok = 1;
  while (ok && (n = read(0, buf, sizeof(buf))) != 0) {
    if (n < 0) { if (errno == EINTR) continue; ok = 0; break; }
    for (ssize_t done = 0; done < n; ) {
      ssize_t w = write(out, buf + done, (size_t) (n - done));
      if (w < 0) { if (errno == EINTR) continue; ok = 0; break; }
      done += w;
    }
  }
  if (close(out) != 0) ok = 0;
  return ok ? 0 : -1;
}

/* A file's bytes to the standard output, as they are, after what the C stream of the
   standard output still holds. How many they were, or -1 when the file could not be read
   or the output not written. */
long lm_show_file(const char *path) {
  int in = open(path, O_RDONLY);
  if (in < 0) return -1;
  fflush(stdout);
  char buf[4096];
  ssize_t n;
  long total = 0;
  int ok = 1;
  while (ok && (n = read(in, buf, sizeof(buf))) != 0) {
    if (n < 0) { if (errno == EINTR) continue; ok = 0; break; }
    for (ssize_t done = 0; done < n; ) {
      ssize_t w = write(1, buf + done, (size_t) (n - done));
      if (w < 0) { if (errno == EINTR) continue; ok = 0; break; }
      done += w;
    }
    total += n;
  }
  close(in);
  return ok ? total : -1;
}

/* Whether the standard input has something to read within `ms` milliseconds: bytes, or
   its end. From the first call on the C stream of the standard input holds nothing back,
   so that the answer is true of the next read through it. */
int lm_input_ready(int ms) {
  static int plain = 0;
  if (!plain) { setvbuf(stdin, NULL, _IONBF, 0); plain = 1; }
  struct pollfd p = { 0, POLLIN, 0 };
  int r = poll(&p, 1, ms);
  if (r < 0) return errno == EINTR ? 0 : 1;
  return r > 0;
}
