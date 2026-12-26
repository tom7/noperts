# Numerical checks of facts about the solids that the proofs don't need.

default : ph-crosscheck.exe dh-boundary.exe real_test.exe

all : default

CC_LIB=../../cc-lib

UNAME := $(shell uname -o)
ifeq ($(findstring Linux,$(UNAME)),Linux)
CXX=clang++
endif

# GMP is optional, but much faster.
GMP_LFLAGS=-lgmp
GMP_CFLAGS=-DBIG_USE_GMP

OPT=-O3 -g
# ASAN=-g -fsanitize=address -fsanitize=undefined

CXXFLAGS=$(ASAN) $(OPT) $(GMP_CFLAGS) -march=native -ffp-contract=off -Wall -Wno-psabi -Wno-unused-function -Wno-sign-compare -I. -I$(CC_LIB) --std=c++23
LFLAGS=$(ASAN) $(GMP_LFLAGS) -flto

CC_LIB_OBJECTS=$(CC_LIB)/ansi.o $(CC_LIB)/arcfour.o $(CC_LIB)/util.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/bignum/big.o $(CC_LIB)/bignum/big-numbers.o

$(CC_LIB)/%.o : $(CC_LIB)/%.cc
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.o : %.cc *.h makefile
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

ph-crosscheck.exe : ph-crosscheck.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

dh-boundary.exe : dh-boundary.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

real_test.exe : real_test.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

test : default
	./real_test.exe
	./ph-crosscheck.exe
	./dh-boundary.exe

clean :
	rm -f *.o *.exe

.PHONY : default all test clean
.SECONDARY :
