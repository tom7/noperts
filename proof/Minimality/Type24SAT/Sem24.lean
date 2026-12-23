module

public import Minimality.OctaTools

@[expose] public section

/-!
# Type 24, SAT bridge layer 1: the real meaning of every shape literal

The type 24 encoder names 305 shape literals of six kinds; their
polynomials are those of the loop's reference decoder (`value`, `normals`, `convex`), which is the decoding the loop
itself uses (the SMT checks, the frame export, the realizer).  This file gives the same definitions in Lean.

Points `x : Nat → ℝ³` (indices `0..6`), the nine facets `A..I = 0..8` with vertex lists `faces`
(012 016 025 0345 046 126 235 236 346), and the normal of facet `t`
  `nrm x t = sig t • (x b - x a) × (x c - x a)`   (`a b c` the first three vertices of `t`),
where `sig` is the loop's `SIG` (from the labelled reference shape: `nrm` points outward).  The literals:
- `[abcd]`     `br a b c d`   `det (b - a, c - a, d - a)`
- `Labc;de`    `lv a b c d e` `det (b - a, c - a, d - e)`
- `Mab.cd.ef.` `mv a b c d e f` `det (a - b, c - d, e - f)`
- `X:pq`       `fc t p q`     `⟪nrm t, p - q⟫`
- `Nrst`       `nv r s t`     `det (nrm r, nrm s, nrm t)`
- `KXabcd`     `kv t a b c d` `⟪(a - b) × (c - d), nrm t⟫`
and the 35 convexity values `cv x t v = -⟪nrm t, x v - x a_t⟫` (`v` off facet `t`, in the loop's convexity list order).
A literal `(name, s)` of a model says `0 < s * val x lit`.

Everything is also defined over any commutative ring on coordinate triples (`V3`, `val3`), with
`val_eq_val3` (the real definitions are the coordinate ones) and `val3_map` (ring homomorphisms commute),
so that exact signs at a rational shape are computed over `ℚ` by `decide` and moved to `ℝ` by `Rat.cast`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.SAT

open Minimality

/-! ### Coordinates over a commutative ring -/

/-- A coordinate triple. -/
structure V3 (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

namespace V3
variable {R S : Type} [CommRing R] [CommRing S]
end V3

/-! ### The facets -/

/-! ### The literals -/

/-- A shape literal kind with its indices (the encoder's name decoded as the loop's reference decoder does). -/
inductive Lit24 where
  /-- `[abcd]`: `det (b - a, c - a, d - a)`. -/
  | br (a b c d : Nat)
  /-- `Labc;de`: `det (b - a, c - a, d - e)`. -/
  | lv (a b c d e : Nat)
  /-- `Mab.cd.ef.`: `det (a - b, c - d, e - f)`. -/
  | mv (a b c d e f : Nat)
  /-- `X:pq`: `⟪nrm X, p - q⟫`. -/
  | fc (t p q : Nat)
  /-- `Nrst`: `det (nrm r, nrm s, nrm t)`. -/
  | nv (r s t : Nat)
  /-- `KXabcd`: `⟪(a - b) × (c - d), nrm X⟫`. -/
  | kv (t a b c d : Nat)
  deriving DecidableEq, Repr

section Coord
variable {R : Type} [CommRing R]

end Coord

/-! ### The real definitions -/

/-! ### Real = coordinates -/

/-! ### Ring homomorphisms -/

section Map
variable {R S : Type} [CommRing R] [CommRing S]

end Map

/-! ### Rational shapes -/

end Minimality.T24.SAT
