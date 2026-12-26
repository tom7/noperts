# The certificates of the main covers of the Septopert family and of the Chipped
# M18. The rules for cc-lib and for the programs that use it are those of the
# other solids (../common/common.mk).

default : mkcert.exe

all : default

include ../common/common.mk

# There are no unit tests.
TESTS :=

COMPACT := ../compact

# Only what is needed here.
CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/ansi.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o

mkcert.exe : mkcert.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# Find the certificates of a solid, and check them.
septopert septopert-m12 septopert-m18 septopert-classic chipped-m18 :
	@$(MAKE) -s -C $(COMPACT) search.exe verify.exe charts.exe chart-verify.exe
	./search.sh $@
	cd $(COMPACT) && ./charts.sh search $@

# Check the certificates of all solids, and write the files for Lean.
lean : default
	@$(MAKE) -s -C $(COMPACT) verify.exe chart-verify.exe chart-lean.exe
	./write-lean.sh
	cd $(COMPACT) && ./charts.sh lean

.PHONY : septopert septopert-m12 septopert-m18 septopert-classic chipped-m18 lean
