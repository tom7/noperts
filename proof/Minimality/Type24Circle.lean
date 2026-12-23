module

public import MathlibSubset
public import Minimality.Type24Lambda
public import Minimality.Type24DS

@[expose] public section

/-!
# Type 24: the circle of 236 (Theorem 20.13) and the uniform statements 20.14, 20.9″, 20.9‴

`FEWER-FACES-PROOFS.md` §20, continued (2) and (3) (subagents UU and cu14, refereed 2026-10-22,
scratch `referee_UU/`, `referee_cu14/`), at `K`'s own metric.

* **Gram entries and X-only depths** (`Gram3`, `Gram3.depth`, `Gram3.cut`, `Type24.gram`,
  `Type24.inner_gram`): a view `d = d_a e_a + d_b e_b + d_c e_c` has the covector `u = G d`
  and the depths `z(v) = z(1) + u · X(v)`; the view cut is `dᵀ G d = ‖d‖² > 0`.  Failure
  patterns as strict rows (`SFails`).
* **Edge crossings with a general axle** (`EdgeRim`, `isRupert_edgeRim`): the rim data of
  `CapRim0` for any edge `r 0 — d` along the view; certified when unimodal or with a
  depth-separated parallel pair (Theorems 7.3, 8.10 with 8.9).
* **E23's three cases** (`e23_good`): with the rim `(3, 6, 1, 0, 5)` and
  (*) `z6 > z1, z0, z5`, `z3 > z0, z5`, the rim is unimodal (`z1 > z3`) or depth-separated by
  `(6; 1 0 5 | 3)` (`z3 > z6`) or `(3; 6 | 5 0 1)` (`z6 > z3 > z1`).
* **Theorem 20.13 with (K̄236)** (`K236bar`, X-only: the ten LPs as one implication;
  `isRupert_circle236_octant`): on the closed obtuse octant `c_ab, c_ac, c_bc ≤ 0`, `T′(6,2)`
  or `S_6` does not fail, or `E23` is DS-good; so `K` is Rupert.  With (K236) on the open octant
  (`K236`, `isRupert_circle236_open`): `T′(6,2)`'s second pattern is excluded by Lemma 20.12
  (S1) (`Cu13.S1`, `Type24.s1_pattern`), with `c5 < ω3 a5` read off `T′(6,2)`'s rim
  (`Type24.c5_lt_of_rimT62`: the geometric half of (S1), from the rim's determinant tests).
* **Corollary 20.14** (`isRupert_type24_obtuse_octant`): the window chain (20.5, 20.11) or
  20.13 with (K̄236) covers the closed obtuse octant.
* **Theorem 20.9″** (`isRupert_type24_uniform_circle`): side-safety (20.8′) and 20.14's
  hypotheses give Rupert at every metric.  **Theorem 20.9‴** (`isRupert_type24_uniform_ds`): the
  same with DS side-safety (20.16), or with the regions of 20.17 (`DSRegionsCovered`,
  `isRupert_type24_uniform_dsRegions`), or with the acute side by 20.17, 20.18 and 20.19
  (`AcuteCovered`, `isRupert_type24_uniform_acute`).

The views are those of §20.22 up to positive factors: `d6 = (1 + ω4) d(s6)` (`view6`) and
`d23 = a3 d(s23) = X3 − X2`; the X-only hypotheses are homogeneous in the views.  The (K236)
LPs are hypotheses (`K236`, `K236bar`), as (H_h), (H_l) are for the window chain; Lemma 20.12
(S2, S4, S5) explains six of them in closed form (`Cu13.S2`, `S4`, `S5`) and is not needed here.
Not formalized: (S3), the four LPs `z3 > z0, z5` in closed form, the per-class certificates of
§20.20 (Proposition 20.7′), the class counts.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Gram entries and depths at a view -/

namespace Gram3

end Gram3

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

/-! ### Edge crossings with a general axle -/

/-! ### E23 and its three cases -/

/-! ### Theorem 20.13 -/

namespace Type24

/-- The view `d0 = (1, 0, ω3)` of `T′(6,2) = 016/236`. -/
noncomputable def d0 (x : Fin 7 → ℝ³) : Fin 3 → ℝ := ![1, 0, omega3 x]

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

/-! ### Theorem 20.13 with (K236) on the open octant -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

/-! ### Corollary 20.14 and the uniform statements -/

end Minimality

end
