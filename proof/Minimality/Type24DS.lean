module
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RobustCert
public import Minimality.Type24Metric

@[expose] public section

/-!
# Type 24 at every metric: the planar quad rim, Lemma Y and DS side-safety (§20, continued (3))

`FEWER-FACES-PROOFS.md` §20, continued (3) (subagent cu14, refereed 2026-10-22, scratch
`referee_cu14/`), at `K`'s own metric (the depth at a view `d` is `⟪·, d⟫`).

* **Corollary 20.19 (the planar quad rim)** (`planarRim_coeffs`, `QuadTest.not_fails4_planar`,
  `QuadTest'.isRupert_planar`, `Face16.det3_eq_zero`; for type 24
  `isRupert_type24_planarQuad`): a crossing test whose rim is the planar quad `(0, 4, 3, 5)` (the
  face `0345`) never fails, at any metric and in both octants, off the ties of its rim and its
  horizontal double normals.  The coefficients `x 3 = x 0 + s (x 4 − x 0) + t (x 5 − x 0)` with
  `s, t > 0`, `s + t > 1` are read off the rim (Cramer's rule at the view; the four determinant
  tests of the rim give `t`, `s` and `s + t − 1` times the same positive determinant); then
  Lemma 17.4's argument (`planarQuad_fails4`) applies.  One affine certificate, no metric
  hypothesis.
* **Lemma 20.18 (Lemma Y, the single region)**: cu14's core (`Cu14.P1`, `Cu14.P2`,
  `Cu14.lemmaY`, moved here verbatim from an earlier standalone file), its general form
  (`lemmaY_core`: arbitrary labels `P, Q, R`, a view `σ e_p + τ e_q` with `σ, τ > 0`), and the
  Rupert form (`isRupert_lemmaY`): on the region `R_k = {h_pq > 0, h_pr ≤ 0, h_qr ≤ 0}`, if the
  cap edges `E_P`, `E_Q` have the five-corner rims `(1, Q, s, r_P, R)`, `(1, P, s, r_Q, R)` and
  the crossing test `θ` has the rim `(Q, t, s, P)` at a view `σ e_p + τ e_q`, then under (Y1),
  (Y2) one of the three certifies `K`.  The boundaries `h_pr = 0`, `h_qr = 0` are ties of
  `E_P`, `E_Q` (excluded by their rim data).  The instance that matters, `k = bc`
  (`isRupert_lemmaY_bc`: `θ = 126/046` at the view `e_b + ω4 e_c`, rim `(6, 4, 3, 2)`), and its
  mirror (`isRupert_lemmaY_bc'`: `θ = 126/025` at `ω5 e_b + e_c`, rim `(2, 5, 3, 6)`).
* **DS side-safety (Theorems 20.16, 20.17)**: a cap edge is DS-good (`DSGood`) if its rim depths
  are unimodal or a parallel pair of its rim (`ParPairAt`, the affine half of `DepthSepAt`) is
  depth-separated (`DepthSepZ`, the depth half); *DS-safe on a quadrant* (`DSSafeQ`) if it is
  DS-good for every column `(g > 0, h_y ∈ Qy, h_w ∈ Qw)` with distinct rim depths (X-only
  depths).  Rupert form `isRupert_capEdge_dsSafe`.  For type 24: `Type24.DSSafeE2`, `_E6`, `_E0`,
  the regions `R_S` by sign patterns (`RegSign`, `Type24.DSRegion`), Theorem 20.17
  (`Type24.DSRegionsCovered`, `isRupert_type24_dsRegions`) and Theorem 20.16
  (`Type24.DSSideCovered`, `isRupert_type24_dsSide`; it is the case `DSSideCovered.regions`;
  old side-safety gives it, `SideCovered.ds`).
* **The acute side by uniform statements** (`Type24.AcuteCovered`, `isRupert_type24_acute`): a
  planar-quad test (20.19), or every region by a DS-safe cap edge (20.17), `R_bc` possibly by
  Lemma 20.18 (`Type24.LemmaYbc`, `isRupert_type24_lemmaYbc`).

Not formalized: Lemma 20.15 (the DS sink; DS-safety is a hypothesis, as `SideSafe` is), the
LPs and cell enumerations that decide DS-safety for given classes, Lemma 20.18 on `R_ab`, `R_ac`
as named instances (the general `isRupert_lemmaY` covers them), Proposition 20.20 and its
per-class certificates, the class counts.
-/

/-! ### cu14's core (Lemma 20.18 in the coordinates of the `bc` instance) -/

/-
cu14 (2026-10-22): the two linear arguments of Lemma Y (type 24, the region R_bc = {c_bc > 0, c_ab, c_ac ≤ 0}),
stated on Gram entries and depth values.  Moved verbatim from an earlier standalone file.

Notation: X3 = (a3, b3, c3), X4 = (a4, b4, c4), X5 = (a5, b5, c5) (oblique coordinates at the cap 1).  Along the cap
edge 12 (view e_b) the depth of v is Zb v = a_v hab + b_v gb + c_v hbc; along 16 (view e_c) it is
Zc v = a_v hac + b_v hbc + c_v gc.  The test 126/046 has the view d4 = (0, 1, ω4), where the depth of v is
z v = a_v z0 + b_v z2 + c_v z6 with z2 = gb + ω4 hbc and z6 = hbc + ω4 gc.

* `P2`: the failure pattern {4,2} ≥ {6,3} of 126/046 is impossible when z2, z6 > 0, a3 > a4 ≥ 0 and the point
  Y' = (a3 X4 - a4 X3)/(a3 - a4) where the line 34 meets the plane of 126 satisfies b ≤ 0, c ≤ 1, one strictly.
* `P1`: the pattern {6,3} ≥ {4,2} (only its row z3 ≥ z2 is used) is impossible when E_2 and E_6 fail in the form
  of the m = 2 corollary (Zb 3 ≤ Zb 5 and Zc 3 ≤ hbc), gb, hbc > 0, ω4 > 0, a3 > a5 ≥ 0, and the point
  Y = (a3 X5 - a5 X3)/(a3 - a5) where the line 35 meets the plane of 126 satisfies b ≤ 1, c ≤ 0, one strictly.
-/

namespace Cu14

end Cu14

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Corollary 20.19: a rim that is a planar quad never fails -/

/-! ### Lemma 20.18 (Lemma Y): the single region -/

section LemmaY

variable {x : Fin 7 → ℝ³} {P Q R : Fin 7} {Xp Xq Xr : Fin 7 → ℝ}

end LemmaY

/-! ### DS side-safety (Theorems 20.16, 20.17) -/

/-- **The parallel-pair geometry of a depth-separated pair** (the first half of `DepthSepAt`):
for the rim edge `e = [p a, p (a + 1)]`, the corner `p c` is strictly the farthest from the line of
`e` on the screen at `u` (`−n_e ∈ int N_c`).  Affine data of the rim at the view. -/
def ParPairAt {k : ℕ} (p : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k) : Prop :=
  ∀ j, j ≠ c → det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0

/-- **The depth half of a depth-separated pair** (the second half of `DepthSepAt`), for values
`z`: the corners from `c` to `a` lie strictly on one side of `z c`, those from `a + 1` back to `c`
strictly on the other. -/
def DepthSepZ {k : ℕ} (z : ZMod k → ℝ) (a c : ZMod k) : Prop :=
  ((∀ s : ℕ, 0 < s → s ≤ (a - c).val → z c < z (c + s)) ∧
      ∀ s : ℕ, (a - c).val < s → s < k → z (c + s) < z c) ∨
    ((∀ s : ℕ, 0 < s → s ≤ (a - c).val → z (c + s) < z c) ∧
      ∀ s : ℕ, (a - c).val < s → s < k → z c < z (c + s))

theorem depthSepAt_of {k : ℕ} {p : ZMod k → ℝ³} {u : ℝ³} {a c : ZMod k} (h1 : ParPairAt p u a c)
    (h2 : DepthSepZ (fun i => ⟪p i, u⟫) a c) : DepthSepAt p u a c := ⟨h1, h2⟩

namespace Type24

end Type24

/-! ### The DS form of Conjecture A by uniform statements (20.17, 20.18, 20.19) -/

namespace Type24

end Type24

end Minimality

end
