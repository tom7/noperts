# search/nopert231: the seeds of #231

`nopert231-root.txt` is where Nopert #231 comes from: the four seed vertices
that Tom's optimizer found (the `rootK` lines). The other lines record how the
optimizer was called, its parameters, and the smallest first-order rigidity
margin that it measured, about 1.85e-4. That number is numerical and not part of
the proof. Each seed is turned by multiples of 72 degrees about the z axis, which
gives the 20 vertices.

The table `seedVertex` in
[`../../proof/Nopert231/Definition.lean`](../../proof/Nopert231/Definition.lean)
was made from this file:

* The seeds are in the opposite order there (seed 0 is `root3`, the top
  pentagon), and multiplied by about 0.976197, so that every vertex has a norm
  slightly below 1.
* The turned seeds were rounded to multiples of 2^-52.
* Then each image of seed 1 was projected to the plane of the other three
  corners of its quadrilateral. So the coordinates of seed 1 have denominators
  of about 260 binary digits.

In the solid, the height of seed 1 is not the one in the table, but the one that
makes the quadrilaterals exactly planar when the seeds are turned exactly.

The program that did this, `codebdd.cc`, is in the git history of this
directory, with the certificate search of the first proof.

The certificate of the present proof (`../../proof/CompactNopert231`) is made by
[`../compact/nopert231.sh`](../compact/nopert231.sh). It reads the seeds
from `Definition.lean`. For the solid and the statement, see
[`../../nopert231.md`](../../nopert231.md).
