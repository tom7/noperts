module
public import Minimality.QuadFacets
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Type 29: Theorem P of §12, partial

Labels of §12 with `a, a', b, b', c, c', d = 0, 4, 1, 3, 2, 5, 6`: the octahedron
`O = K − 6` has the opposite pairs `(0, 4)`, `(1, 3)`, `(2, 5)` (`F : OctFacets a a' b b' c c'`),
and the cap `6` lies on the plane `145` (`a'bc'`), strictly beyond `345` (`a'b'c'`) and
strictly beneath the other six faces of `O` (`IsCap29`); conversely such a point gives
type 29 (Lemma 0 (a)).  The automorphism `σ = (0 2)(4 5)` is `IsCap29.sigma`.

* **Lemma 0 (b)** — `IsCap29.coords`: `6 = 1 + s (4 − 1) + t (5 − 1)` with `s, t > 0`,
  `s + t > 1`.
* **Lemma 3 (the quad edges at 1 always lift)** — (a) `isRupert_type29_14`: a quad edge
  `1 → 4` of `O` forces `t < 1`, so `6` is a middle (Lemma 2); (b)
  `isRupert_type29_41`: a quad edge `4 → 1` with `t < 1` lifts by Lemma 2, with `t > 1`
  by the far-end lift `isRupert_lift_far` (`Type29/Lift.lean`: the up/down-face rule
  and the contradiction argument); `t = 1` would make `56 ∥ 14`.  At `15`:
  `isRupert_type29_15`, `isRupert_type29_51` (by `σ`).
* **Lemma 4 (the cap is hidden)** — `type29_hidden_03`, `type29_hidden_05` (and by `σ`
  `2 → 3`, `2 → 4`): at the views along these quad edges `6` is hidden
  (`quadHidden_of_beneath`; the paper's finer `P6 ∈ int P(345)` is not needed), so
  Lemma 2 applies: `isRupert_type29_03`, `isRupert_type29_05`, `isRupert_type29_23`,
  `isRupert_type29_24`.
* **Theorem P** — `isRupert_type29_C1` (clause C1: an inner-tailed quad edge of `O` in
  `G = {1→4, 4→1, 1→5, 5→1, 0→3, 0→5, 2→3, 2→4}`, `Type29C1`), `isRupert_type29_C2`
  (clause C2: `K − 5` an octahedron with an inner-tailed quad edge along `14` with
  `t > 1` or along `46` with `s < 1`, `Type29C2`; `K − 4` by `σ`),
  `isRupert_type29_C3` (clause C3: an inner-tailed quad edge of any octahedron `K − m`
  with `m` hidden), and `isRupert_type29_P` (any of them).  General position: `GenPos`
  (no two segments parallel or orthogonal: distinct depths, no touching, `s, t ≠ 1`),
  `NoPlaneParallel` (Lemma 3 (b)'s corner condition), `NoHDNAt` at the views along the
  segments (no horizontal double normal), and no planar equator (`κ ≠ 0`) of the
  octahedron used.  Theorem P is partial: it does not show that some clause always
  holds, so there is no `not_type29_of_isNopert`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### General position at an edge view -/

/-! ### The cap -/

/-- The cap `d` (`6`) of a type-29 point set over the octahedron `O` with opposite
pairs `(a, a') = (0, 4)`, `(b, b') = (1, 3)`, `(c, c') = (2, 5)`: on the plane of
`a'bc'` (`145`, which becomes the quadrilateral `1456`), strictly beyond `a'b'c'`
(`345`), strictly beneath the other six faces. -/
structure IsCap29 {a a' b b' c c' : ℝ³} (F : OctFacets a a' b b' c c') (d : ℝ³) : Prop where
  a'bc' : F.a'bc'.f d = 0
  a'b'c' : 0 < F.a'b'c'.f d
  abc : F.abc.f d < 0
  abc' : F.abc'.f d < 0
  ab'c : F.ab'c.f d < 0
  ab'c' : F.ab'c'.f d < 0
  a'bc : F.a'bc.f d < 0
  a'b'c : F.a'b'c.f d < 0

/-! ### Lemma 3: the quad edges at 1 always lift -/

/-! ### Lemma 4: the cap is hidden -/

/-! ### Theorem P, clause C1 -/

/-! ### Theorem P, clauses C2 and C3 -/

end Minimality

end
