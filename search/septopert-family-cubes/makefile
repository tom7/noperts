# The certificates for the cubes of solids near the Septopert Classic. The
# program needs only cc-lib, not the code in ../common (which is for the
# search of one solid); the build rules are from ../common/common.mk.
include ../common/common.mk

default : make-cubes.exe

# The same results on every machine: no fused multiply-add.
CXXFLAGS += -ffp-contract=off

make-cubes.exe : make-cubes.o decompose.o motion-lp.o cone.o family.o $(CC_LIB)/arcfour.o $(CC_LIB)/util.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"
