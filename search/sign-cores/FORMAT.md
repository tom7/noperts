# The format of the sign cores

`README.md` says what a sign core is. This page describes the
certificates that the programs write and Lean reads, and the files of
the search.

## What a core is about

The type is given as a list of faces. Lean derives from it what the
solid satisfies; the core only names facts.

* **Vectors**: the edge `x a - x b` has the code `8 a + b` (octal `0oab`, with
  `a < b`), and the outer normal of the face `t` has `64 + t` (`0o10t`).
* **Atoms**, the numbers whose signs matter: `Key.dot u v` is the inner
  product `<u, v>`, `Key.det u v w` the determinant, and `Key.wedge a b c d`
  is `<a x b, c x d>`.
* **States**: a set of facts "the atom `i` doesn't have the sign `s`",
  as the bits `3 i + s` of one natural number (`s = 0, 1, 2` for negative,
  zero, positive).
* **Relations**, for a linear function `f`, which is an inner product with a
  vector, a determinant with two vectors, or `<u x v, u x .>`:
  * triangle: `f(a - b) + f(b - c) = f(a - c)` for three vertices;
  * Cramer: Cramer's rule for four vectors, and `f` of both sides;
  * double cross product: `f((a x b) x c) = <a, c> f(b) - <b, c> f(a)`;
  * parallel vectors: if `|a x b|^2 = 0`, then `f(a x b) = 0`.

  Not all signs of the terms of a sum that is zero are possible: this is what a
  relation excludes.
* **Leaves**: a view along `u`, turned a little toward `d`, and then a
  little toward the normal of a face or away from it. For the facings,
  the heights and the slopes, the first of the three that isn't zero
  decides. A leaf excludes the states in which it gives an inward
  motion: a *plain* leaf if the heights along the outline have one
  peak, a *split* leaf if the outline can be cut along an edge.
* **Exceptions**: conditions on the signs under which the core claims
  nothing. The solids that satisfy one are proved by hand
  (`hasInwardMotion_of_core_except` in `Main.lean`).
* **Lemmas**: a state that is impossible, with steps. A step names one
  constraint (a relation, a leaf, an exception or an earlier lemma)
  and the atom that it says something about. The last lemma is the
  empty state, so no solid is left.

In the Lean file all this is packed into large numbers, which
`Check.lean` reads digit by digit (the functions `read...`). This is
only for the speed of the kernel; the comment at the top of each file
lists the views. There can be at most 4096 atoms, and 16384
constraints and lemmas.

## The files of the search

All files are text, and the programs stop at lines that they don't
understand (`line.h`). Here vectors have other numbers: 0 to 20 are
the edges `ab` with `a < b` in lexicographic order, `32 + t` is the
normal of the face `t`, and `-1` means that there is no second factor.

    ./search.exe type seed menu-level leaf-rounds starts out.pool [hints]
    ./refine.exe in.pool out.core seed rounds cadical [limit]
    ./write.exe in.core Out.lean

* A negative `type` is the type with the other orientation. The menu
  level says how many relations and views the search knows; 2 is a
  good start, and 5 is everything.
* `refine.exe` can continue with a core in the place of the pool. With
  a limit of 150, cadical may learn at most 1.5 times what the best
  proof needed. Without it, large cores hardly get smaller.
* Lines of hints:
  * `view a b`, `split a b`: directions to try first, for plain and
    split leaves;
  * `c n` and `n` times `kind v0 v1 v2 v3 signs`: an exception. The kind
    is 0 for an inner product, 1 for a determinant, 2 for a wedge.
    `signs` is the set of signs that the number doesn't have, so 5
    means that it is zero, 6 that it is negative, and 3 that it is
    positive;
  * `r ...`, `l ...`: relations and leaves of an earlier core;
  * `parallel a b`: `a` and `b` are parallel in some of the solids;
  * `determinants`: also sums and Cramer's rule for determinants of
    three edges.
* If the search ends with "Signs that nothing in the menu excludes",
  then a view or a relation is missing, or an exception. The signs
  needn't belong to a real solid.
