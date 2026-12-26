module

public import SnubDodecahedron.WikipediaSnub

@[expose] public section

/-!
# The snub dodecahedron

Wikipedia's definition (Snub dodecahedron, Cartesian coordinates): with φ
the golden ratio and ξ ≈ 0.94315 the real zero of x³ + 2x² − φ², the 60
vertices are the images of

  p = (φ² − φ²ξ, −φ³ + φξ + 2φξ², ξ)

under repeated multiplication by M₁ (the rotation by 2π/5 about (0, 1, φ))
and M₂ (the cyclic shift of coordinates, the rotation by 2π/3 about
(1, 1, 1)). `SnubOrbit` is that set, literally; `snubDodecahedron` is the
same 60 points as a `Finset` (`mem_snubDodecahedron_iff`); both are defined in
`SnubDodecahedron.WikipediaSnub`, shared with the pentagonal hexecontahedron (the
snub's polar dual). A polyhedron is
*a* snub dodecahedron (`IsSnubDodecahedron`) when its vertices are the image
of these under a similarity: a rotation or reflection, a positive scaling
and a translation. Both mirror images are included.

The same solid is cc-lib's `SnubDodecahedron()` (polyhedra.cc), checked
numerically: its normalized vertices are a rotation of these.
-/

open Noperts Noperts.WikipediaSnub

namespace SnubDodecahedron

/-- A snub dodecahedron: the image of `snubDodecahedron` under a similarity
(an orthogonal map, possibly a reflection, a positive scaling and a
translation). -/
def IsSnubDodecahedron (V : Finset ℝ³) : Prop :=
  ∃ (c : ℝ³) (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), 0 < s ∧
    M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    V = snubDodecahedron.image fun x => c + s • M.toEuclideanLin x

end SnubDodecahedron
