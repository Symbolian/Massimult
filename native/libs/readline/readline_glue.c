#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <readline/readline.h>
#include <readline/history.h>

/* Completer supplied by Idris: the text before the cursor and the word under
   it in, a newline-separated candidate list out. The reply is owned by the
   Scheme runtime: it is copied at once and never freed here. */
typedef char *(*lb_completer_fn)(const char *line_before_cursor, const char *word);

static lb_completer_fn completer = NULL;
static char *cand_buf = NULL;    /* our copy of the last reply */
static char **cand_words = NULL; /* NULL-terminated pointers into cand_buf */

static void free_candidates(void) {
    free(cand_words);
    free(cand_buf);
    cand_words = NULL;
    cand_buf = NULL;
}

static void split_candidates(const char *reply) {
    cand_buf = strdup(reply);
    if (!cand_buf) return;
    int count = 0;
    for (const char *p = cand_buf; *p; p++)
        if (*p == '\n') count++;
    cand_words = malloc((count + 2) * sizeof(char *));
    if (!cand_words) {
        free(cand_buf);
        cand_buf = NULL;
        return;
    }
    int n = 0;
    char *save = NULL;
    for (char *tok = strtok_r(cand_buf, "\n", &save); tok; tok = strtok_r(NULL, "\n", &save))
        cand_words[n++] = tok;
    cand_words[n] = NULL;
}

/* readline's generator: one candidate per call; readline frees the copies. */
static char *lb_entry(const char *text, int state) {
    static int idx;
    (void)text;
    if (!state) idx = 0;
    if (!cand_words || !cand_words[idx]) return NULL;
    return strdup(cand_words[idx++]);
}

/* matches[0] is the common prefix; the candidates start at 1 (at 0 when alone). */
static int all_end_with(char **matches, char c) {
    int i = matches[1] ? 1 : 0;
    for (; matches[i]; i++) {
        size_t n = strlen(matches[i]);
        if (n == 0 || matches[i][n - 1] != c) return 0;
    }
    return 1;
}

static char **complete(const char *text, int start, int end) {
    (void)start;
    rl_attempted_completion_over = 1;
    if (!completer) return NULL;
    char *line = strndup(rl_line_buffer, (size_t)end);
    const char *reply = completer(line ? line : "", text);
    free(line);
    free_candidates();
    if (reply) split_candidates(reply);
    char **matches = rl_completion_matches(text, lb_entry);
    /* A directory keeps the cursor inside it; paths list as base names. */
    if (matches && all_end_with(matches, '/')) rl_completion_suppress_append = 1;
    if (matches && strchr(matches[0], '/')) rl_filename_completion_desired = 1;
    return matches;
}

/* idrisrl_set_completer: install the Idris completer; the word under the
   cursor is the text after the last blank. */
void idrisrl_set_completer(lb_completer_fn f) {
    completer = f;
    rl_attempted_completion_function = complete;
    rl_completer_word_break_characters = " ";
}

/* idrisrl_readline: wraps readline(); returns NULL on EOF */
char *idrisrl_readline(const char *prompt) {
    return readline(prompt);
}

/* idrisrl_add_history: wraps add_history() */
void idrisrl_add_history(const char *line) {
    add_history(line);
}

/* idrisrl_free: free a string returned by idrisrl_readline */
void idrisrl_free(char *s) {
    free(s);
}

void idrisrl_stifle_history(int max) {
    stifle_history(max);
}

void idrisrl_read_history(const char *path) {
    read_history(path);
}

void idrisrl_write_history(const char *path) {
    write_history(path);
}
