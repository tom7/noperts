# Finds the sign cores of the minimality proof. See README.md.

include ../common/common.mk

default : search.exe refine.exe write.exe tests
all : default

TESTS := sign-cores_test

tests : sign-cores_test.exe

OBJECTS=solid-type.o algebra.o menu.o random-solid.o solver.o line.o

CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/arcfour.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/ansi.o

%_test.exe : %_test.o $(OBJECTS) $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

write.exe : write.o $(OBJECTS) $(CC_LIB)/bignum/big.o $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

refine.exe : refine.o $(OBJECTS) $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

search.exe : search.o $(OBJECTS) $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

# The core for a type: "make core09". The arguments of the search are the menu
# level, the rounds for each leaf, and the number of starts.
PROOF=../../proof/Minimality/SignCore
SEARCH_ARGS=2 40 1
ROUNDS=3000
core21 : ROUNDS=500
# How much cadical may learn: see refine.cc.
LIMIT=150

# cadical comes with Lean.
CADICAL=$(dir $(shell cd ../../proof && elan which lean))cadical

core% : search.exe refine.exe write.exe
	./search.exe $* 1 $(SEARCH_ARGS) $*.pool hints/$*.txt
	./refine.exe $*.pool $*.core 1 $(ROUNDS) $(CADICAL) $(LIMIT)
	./write.exe $*.core $(PROOF)/Core$*.lean

# Puts the relations and leaves of the core in the place of those in the hints.
hints% :
	grep -v '^[rl]' hints/$*.txt > $*.hints
	grep '^[rl]' $*.core >> $*.hints
	mv $*.hints hints/$*.txt
