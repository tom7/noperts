# Sign cores for the minimality proof

A *sign core* proves that every solid of a combinatorial type has an
inward motion. It lives entirely on the signs of numbers: inner
products, determinants and inner products of cross products of the
edges and the outer normals of the solid. It has

* relations between these numbers: the sum of a linear function around
  a triangle, Cramer's rule, and the double cross product. One more
  says that linear functions are zero at the cross product of parallel
  vectors;
* leaves: a view from which the solid passes through itself, and the
  signs that show this. The view is along a vector u, turned a little
  toward another one, and then a little toward the normal of a face or
  away from it. A number that is zero for the first has the sign of
  the next;
* lemmas, each of them a set of signs that is impossible, with the
  constraints from which this follows. The last lemma is the empty
  set.

The checker is `proof/Minimality/SignCore/Check.lean`. `FORMAT.md`
describes the certificates and the files of the search.

* `search.exe` collects a pool of relations and leaves that together
  exclude all signs. It is a SAT solver in which a variable has three
  values and the relations propagate by themselves; relations and
  leaves enter only when the current signs violate them.
* `refine.exe` makes a core from the pool. It gives relations and
  leaves to the SAT solver cadical, whose proof becomes the lemmas.
  Then it tries again without some of them and with others from the
  pool, as long as the core gets smaller. cadical is part of the Lean
  toolchain; the makefile finds it with `elan`.
* `write.exe` works out the steps of each lemma and writes the Lean
  file.
* `sign-cores_test.exe` compares the relations and the rules for the
  names of the numbers with random solids of every type.

Build: `../../get-cc-lib.sh`, then `make`.

`make core09` runs the three programs for type 09 and writes
`proof/Minimality/SignCore/Core09.lean`, and likewise for the other
types. The same hints and the same version of cadical give the same
file. The cores in the repository were made with cadical 2.1.2, which
comes with Lean 4.36.0. The version in `proof/lean-toolchain` brings a
newer cadical, which finds a different core that is just as valid.
This gives the same file as in the repository:

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 make core09
```

`hints/NN.txt` says where the search for type NN starts: `view` and
`split` lines are directions that are good to look along, for plain
and split leaves; `r` and `l` lines are the relations and leaves of an
earlier core; `c` lines are the exceptions, sets of signs for which
the core claims nothing, in the orientation of the type in
`solid-type.cc` (determinants have the opposite sign in the mirror
image). A line `parallel a b` says that the vectors `a` and `b` are
parallel in some solids; only then the search uses the relations for
this. The line `determinants` adds the relations between the
determinants of three edges to the menu: sums around a triangle and
Cramer's rule for the function det(a, b, .) of two edges. `line.h`
describes the lines; the programs stop at one that they don't
understand. The checker doesn't depend on these files. Without the `r`
lines (tried for type 09) the search takes longer, and the core is
about 3 times as large. `make hints09` replaces the `r` and `l` lines
by those of the core that is there. If there are `l` lines, then all
these relations and leaves go to the pool in any case. Then the search
may also end with signs left over, since refine.exe finds the earlier
proof in the pool. For the large cores it is worth repeating `make
hints21 core21` a few times and keeping the hints with the smallest
core. In these files and in the cores, 0 to 20 are the edges `ab` with
`a < b` in lexicographic order, `32 + t` is the normal of face `t`, a
pair is a cross product, and `-1` stands for no second factor.

`hints/29.txt` is for the part of type 29 without the obtuse corner.
No proof uses it. The search succeeds, but the best core that we found
would be nearly twice as large as the SAT proof that is there, and
would need more memory to check.
