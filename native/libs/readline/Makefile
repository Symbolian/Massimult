OS := $(shell uname -s)

ifeq ($(OS),Darwin)
  LIB_EXT = dylib
  SHARED  = -dynamiclib
else
  LIB_EXT = so
  SHARED  = -shared
endif

LIB    = libidrisreadline.$(LIB_EXT)
CC    ?= cc
OUTDIR ?= $(shell pwd)/../../../build/exec/LambdaMachine_app

# Locate readline: pkg-config first, then brew (macOS only), then system default.
HAS_PKGCONFIG := $(shell pkg-config --exists readline 2>/dev/null && echo yes)
ifeq ($(HAS_PKGCONFIG),yes)
  RL_CFLAGS  := $(shell pkg-config --cflags readline)
  RL_LDFLAGS := $(shell pkg-config --libs   readline)
else ifeq ($(OS),Darwin)
  BREW_PREFIX := $(shell brew --prefix readline 2>/dev/null)
  ifneq ($(BREW_PREFIX),)
    RL_CFLAGS  = -I$(BREW_PREFIX)/include
    RL_LDFLAGS = -L$(BREW_PREFIX)/lib -lreadline
  else
    RL_CFLAGS  =
    RL_LDFLAGS = -lreadline
  endif
else
  RL_CFLAGS  =
  RL_LDFLAGS = -lreadline
endif

all: $(OUTDIR)/$(LIB)

$(OUTDIR)/$(LIB): readline_glue.c
	mkdir -p $(OUTDIR)
	$(CC) $(RL_CFLAGS) $(SHARED) -fPIC -o $@ $< $(RL_LDFLAGS)

clean:
	rm -f $(OUTDIR)/$(LIB)

.PHONY: all clean
