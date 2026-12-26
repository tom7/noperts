# Build rules shared by the makefiles of the Septopert family's searches and of
# ../compact-septopert, which include this file and then list their targets.

CC_LIB := ../../cc-lib

.DEFAULT_GOAL := default

# The unit tests (`make test` runs them).
TESTS :=

UNAME := $(shell uname -o)
ifeq ($(findstring Linux,$(UNAME)),Linux)
CC=clang
CXX=clang++
endif

# This is optional; if you want to use plain C++ code, just
# comment it out. But GMP is much faster.
GMP_LFLAGS=-lgmp
GMP_CFLAGS=-DBIG_USE_GMP

# On Mac, this is how I get them
ifeq ($(findstring Darwin,$(UNAME)),Darwin)
GMP_LFLAGS=`pkg-config --libs gmp`
GMP_CFLAGS=`pkg-config --cflags gmp` -DBIG_USE_GMP
endif

# Use mimalloc if it is installed. (Then clang prints its whole path here.)
MALLOC_LFLAGS := $(if $(findstring /,$(foreach ext,so dylib a,$(shell clang++ -print-file-name=libmimalloc.$(ext)))),-lmimalloc)

# for profiling (Very Sleepy)
# OPT=-O -g -gcodeview
OPT=-O3 -flto=thin -g
# ASAN=-g -fsanitize=address -fsanitize=undefined
# OPT=-O

# REMARKS=-Rpass=loop-vectorize -Rpass-missed=loop-vectorize -Rpass-analysis=loop-vectorize

CXXFLAGS=$(REMARKS) $(ASAN) $(OPT) $(GMP_CFLAGS) -march=native -mtune=native -Wall -Wno-psabi -Wno-unused-function -Wno-sign-compare -I. -I$(CC_LIB) --std=c++23
LFLAGS=$(ASAN) $(GMP_LFLAGS) -flto -lz $(MALLOC_LFLAGS)

# Every object depends on every header.
HEADERS := $(wildcard *.h)

$(CC_LIB)/%.o : $(CC_LIB)/%.cc
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.o : %.cc $(HEADERS) makefile ../common/common.mk
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

# Runs every unit test.
test : default
	@failed=""; for t in $(TESTS); do echo "== $$t"; ./$$t.exe || failed="$$failed $$t"; done; \
	  if [ -n "$$failed" ]; then echo "FAILED:$$failed"; exit 1; fi; echo "all tests passed"

clean :
	rm -f *.o *.exe

.PHONY : default all test clean
