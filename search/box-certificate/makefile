# Certificates for proof/Minimality/BoxCert.lean. See README.md.

default : type29-needle.exe

all : default

CC_LIB=../../cc-lib

UNAME := $(shell uname -o)
ifeq ($(findstring Linux,$(UNAME)),Linux)
CXX=clang++
endif

OPT=-O3 -g
# ASAN=-g -fsanitize=address -fsanitize=undefined

# Without -ffp-contract=off the certificate that is found would depend on the
# compiler.
CXXFLAGS=$(ASAN) $(OPT) -march=native -ffp-contract=off -Wall -Wno-sign-compare -I. -I$(CC_LIB) --std=c++23
LFLAGS=$(ASAN) -flto

CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/ansi.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o

$(CC_LIB)/%.o : $(CC_LIB)/%.cc
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.o : %.cc *.h makefile
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.exe : %.o box-certificate.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# Writes the certificates of the Lean proof.
needle : type29-needle.exe
	./type29-needle.exe ../../proof/Minimality/Type29/NeedleTrees.lean

clean :
	rm -f *.o *.exe

.PHONY : default all needle clean
.SECONDARY :
