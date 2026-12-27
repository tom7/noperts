# Sign cores for the minimality proof

A *sign core* proves that every solid of a combinatorial type has an inward
motion. It lives entirely on the signs of numbers: inner products, determinants
and inner products of cross products of the edges and the outer normals of the
solid. It has

* relations between these numbers: the sum of a linear function around a
  triangle, Cramer's rule, and the double cross product;
* leaves: a view from which the solid passes through itself, and the signs that
  show this;
* lemmas, each of them a set of signs that is impossible, with the constraints
  from which this follows. The last lemma is the empty set.

The checker is `proof/Minimality/SignCore/Check.lean`.

* `search.exe` finds a core. It is a SAT solver in which a variable has three
  values and the relations propagate by themselves; relations and leaves enter
  only when the current signs violate them. Then it leaves out constraints and
  solves again, as long as the core gets smaller. The result depends only on the
  arguments.
* `write.exe` works out the steps of each lemma and writes the Lean file.
* `sign-cores_test.exe` compares the relations and the rules for the names of the
  numbers with random solids of every type.

`make core09` finds the core of type 09 and writes
`proof/Minimality/SignCore/Core09.lean`, and likewise for the other types.

`hints/NN.txt` says where the search for type NN starts: `view` and `split` lines
are directions that are good to look along, for plain and split leaves; `r` lines
are relations that are likely to be useful; `c` lines are the exceptions, sets of
signs for which the core claims nothing. The checker doesn't depend on these
files. In them and in the cores, 0 to 20 are the edges `ab` with `a < b` in
lexicographic order, `32 + t` is the normal of face `t`, a pair is a cross
product, and `-1` stands for no second factor.
