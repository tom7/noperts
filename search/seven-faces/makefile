# The certificate for solids with seven faces and a symmetry of order three.
# See README.md.

default : search.exe write-lean.exe tests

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

# Without -ffp-contract=off the certificate that is found would depend on the
# compiler. (The exact test would accept it in any case.)
CXXFLAGS=$(ASAN) $(OPT) $(GMP_CFLAGS) -march=native -ffp-contract=off -Wall -Wno-sign-compare -I. -I$(CC_LIB) --std=c++23
LFLAGS=$(ASAN) $(GMP_LFLAGS) -flto

CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/ansi.o $(CC_LIB)/arcfour.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/bignum/big.o $(CC_LIB)/bignum/big-numbers.o

OBJECTS=chart.o exact-leaf.o center.o leaf-search.o certificate.o

tests : seven-faces_test.exe

$(CC_LIB)/%.o : $(CC_LIB)/%.cc
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.o : %.cc *.h makefile
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.exe : %.o $(OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

test : tests
	./seven-faces_test.exe

clean :
	rm -f *.o *.exe

.PHONY : default all tests test clean
.SECONDARY :
