# The search for the compact certificate, and the programs that check its
# output and write it for Lean. The rules for cc-lib and for the programs that
# use it are those of the other solids (../common/common.mk).
#
# Another solid can have its own directory next to this one. Its makefile:
#   SOLID := solid-….h
#   include ../compact-septopert/makefile
# It compiles these sources with its solid.

default : far local mkcert.exe mklocal.exe vcert.exe cover.exe exact-check_test.exe local-cert_test.exe chart-pack_test.exe

all : default

# The solid's header (see solid-septopert.h).
SOLID ?= solid-septopert.h

COMPACT := ../compact-septopert
COMPACT_HEADERS := $(wildcard *.h) $(wildcard $(COMPACT)/*.h)

include ../common/common.mk
vpath %.cc $(COMPACT)

TESTS := exact-check_test local-cert_test chart-pack_test

SOLID_CFLAGS=-I. -I$(COMPACT) -DSOLID='"$(SOLID)"'
CXXFLAGS+=$(SOLID_CFLAGS)

# far.cc and local.cc use gmpxx, and nothing from cc-lib. Another compiler can
# round differently in the linear programs, and then the search finds other
# certificates; these are the flags that far.txt and cert/ were made with.
SEARCH_CXX=g++
SEARCH_CXXFLAGS=-std=gnu++20 -O3 -march=native $(SOLID_CFLAGS)
SEARCH_LFLAGS=-lgmpxx -lgmp -lpthread

# Only what is needed here.
CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/ansi.o $(CC_LIB)/arcfour.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/bignum/big.o $(CC_LIB)/bignum/big-numbers.o $(CC_LIB)/bignum/polynomial.o

COMPACT_OBJECTS=mkcert.o mklocal.o vcert.o cover.o chart-pack.o chart-pack_test.o local-cert.o local-cert_test.o exact-check.o exact-check_test.o
$(COMPACT_OBJECTS) : $(COMPACT_HEADERS)

# runloc.sh runs ./local.
far local : % : %.cc $(COMPACT_HEADERS) makefile
	@$(SEARCH_CXX) $(SEARCH_CXXFLAGS) $< -o $@ $(SEARCH_LFLAGS)
	@echo -n "!"

mkcert.exe : mkcert.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

mklocal.exe : mklocal.o local-cert.o chart-pack.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

vcert.exe : vcert.o exact-check.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

cover.exe : cover.o local-cert.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

exact-check_test.exe : exact-check_test.o exact-check.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

local-cert_test.exe : local-cert_test.o local-cert.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

chart-pack_test.exe : chart-pack_test.o chart-pack.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# The rule in common.mk removes the objects and *.exe.
clean : clean-search

clean-search :
	rm -f far local

.PHONY : clean-search
