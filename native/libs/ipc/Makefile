OS := $(shell uname -s)

ifeq ($(OS),Darwin)
  LIB_EXT = dylib
  SHARED  = -dynamiclib
else
  LIB_EXT = so
  SHARED  = -shared
endif

LIB    = liblmipc.$(LIB_EXT)
CC    ?= cc
OUTDIR ?= $(shell pwd)/../../../build/exec/LambdaMachine_app

all: $(OUTDIR)/$(LIB)

$(OUTDIR)/$(LIB): lm_ipc.c
	mkdir -p $(OUTDIR)
	$(CC) $(SHARED) -fPIC -o $@ $<

clean:
	rm -f $(OUTDIR)/$(LIB)

.PHONY: all clean
