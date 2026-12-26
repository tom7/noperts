# The search for compact certificates, for any solid. See README.md.

default : search.exe verify.exe stats.exe write-lean.exe charts.exe chart-verify.exe chart-lean.exe field-charts.exe field-verify.exe field-lean.exe vertex-lists.exe plane-solid.exe snub-tables.exe tests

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

# Without -ffp-contract=off the result of the linear programs, and so the
# certificate that is found, would depend on the compiler. (The exact test
# would accept it in any case.)
CXXFLAGS=$(ASAN) $(OPT) $(GMP_CFLAGS) -march=native -ffp-contract=off -Wall -Wno-psabi -Wno-unused-function -Wno-sign-compare -I. -I$(CC_LIB) --std=c++23
LFLAGS=$(ASAN) $(GMP_LFLAGS) -flto

CC_LIB_OBJECTS=$(CC_LIB)/util.o $(CC_LIB)/ansi.o $(CC_LIB)/arcfour.o $(CC_LIB)/base/logging.o $(CC_LIB)/base/stringprintf.o $(CC_LIB)/bignum/big.o $(CC_LIB)/bignum/big-numbers.o

EXACT_OBJECTS=solid.o golden-region.o certificate.o exact-test.o stats.o
SEARCH_OBJECTS=$(EXACT_OBJECTS) shadow.o simplex.o leaf-lp.o leaf-search.o rollout.o tree-search.o

CHART_OBJECTS=solid.o golden-region.o chart-spec.o chart-poly.o chart.o chart-certificate.o max-margin.o exact-program.o chart-leaf.o chart-search.o certificate.o chart-pack.o

FIELD_OBJECTS=chart-poly.o field-poly.o field-chart.o field-spec.o field-certificate.o max-margin.o exact-program.o shadow.o field-leaf.o field-search.o certificate.o field-pack.o

TESTS=solid_test.exe certificate_test.exe exact-test_test.exe shadow_test.exe simplex_test.exe leaf-lp_test.exe leaf-search_test.exe tree-search_test.exe tree-parts_test.exe
CHART_TESTS=chart-spec_test.exe chart-poly_test.exe chart_test.exe max-margin_test.exe exact-program_test.exe chart-certificate_test.exe chart-leaf_test.exe chart-search_test.exe chart-pack_test.exe
FIELD_TESTS=field-poly_test.exe field-chart_test.exe field-spec_test.exe field-certificate_test.exe field-search_test.exe field-pack_test.exe

tests : $(TESTS) $(CHART_TESTS) $(FIELD_TESTS)

$(CC_LIB)/%.o : $(CC_LIB)/%.cc
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

%.o : %.cc *.h makefile
	@$(CXX) $(CXXFLAGS) -c $< -o $@
	@echo -n "."

search.exe : search.o $(SEARCH_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

stats.exe : stats-main.o $(EXACT_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

write-lean.exe : write-lean.o tree-parts.o $(EXACT_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

vertex-lists.exe snub-tables.exe : %.exe : %.o snub-field.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

plane-solid.exe : plane-solid.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# Shares nothing with the search.
verify.exe : verify.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

charts.exe : chart-main.o $(CHART_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

chart-lean.exe : chart-lean.o $(CHART_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# For the local charts. This shares nothing with the search either.
chart-verify.exe : chart-verify.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# Charts over a number field.
field-charts.exe : field-main.o $(FIELD_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

field-lean.exe : field-lean.o $(FIELD_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

# Shares nothing with the search.
field-verify.exe : field-verify.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

$(FIELD_TESTS) : %_test.exe : %_test.o $(FIELD_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

$(CHART_TESTS) : %_test.exe : %_test.o $(CHART_OBJECTS) $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

%_test.exe : %_test.o $(SEARCH_OBJECTS) tree-parts.o $(CC_LIB_OBJECTS)
	@$(CXX) $^ -o $@ $(LFLAGS)
	@echo -n "!"

test : tests
	@for t in $(TESTS) $(CHART_TESTS) $(FIELD_TESTS); do echo "== $$t"; ./$$t || exit 1; done

clean :
	rm -f *.o *.exe

.PHONY : default all tests test clean
.SECONDARY :
