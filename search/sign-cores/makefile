# Finds the sign cores of the minimality proof. See README.md.

include ../common/common.mk

default : search.exe write.exe tests
all : default

TESTS := sign-cores_test

tests : sign-cores_test.exe

OBJECTS=solid-type.o algebra.o menu.o random-solid.o solver.o

CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/arcfour.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/ansi.o

%_test.exe : %_test.o $(OBJECTS) $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

write.exe : write.o solid-type.o algebra.o menu.o $(CC_LIB)/bignum/big.o $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)

search.exe : search.o $(OBJECTS) $(CC_LIB_OBJECTS)
	$(CXX) $(CXXFLAGS) $^ -o $@ $(LFLAGS)
