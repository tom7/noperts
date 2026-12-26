# The certificates for the family of the Septopert (README.md). The program
# needs only cc-lib, not the code in ../common (which is for the search of one
# solid); the build rules are from ../common/common.mk.
include ../common/common.mk

default : make-boxes.exe

all : default

UTIL_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o

# The same results on every machine: no fused multiply-add.
CXXFLAGS += -ffp-contract=off

make-boxes.exe : make-boxes.o decompose.o fit.o motion-lp.o rule.o lean-module.o cone.o family.o $(CC_LIB)/arcfour.o $(UTIL_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"
