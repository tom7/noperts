# The certificates for the cubes of solids near the Septopert Classic. The
# programs need only cc-lib, not the code in ../common (which is for the
# search of one solid); the build rules are from ../common/common.mk.
include ../common/common.mk

TESTS := kernel-modules_test

default : make-cubes.exe make-modules.exe kernel-modules_test.exe

all : default

UTIL_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o

# The same results on every machine: no fused multiply-add.
CXXFLAGS += -ffp-contract=off

make-cubes.exe : make-cubes.o decompose.o motion-lp.o cone.o family.o $(CC_LIB)/arcfour.o $(UTIL_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

make-modules.exe : make-modules.o kernel-modules.o $(CC_LIB)/ansi.o $(UTIL_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

kernel-modules_test.exe : kernel-modules_test.o kernel-modules.o $(CC_LIB)/ansi.o $(UTIL_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"
