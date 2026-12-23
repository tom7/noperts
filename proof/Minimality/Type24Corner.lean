module

public import Minimality.Type24Cap

@[expose] public section

/-!
# Type 24 near the cube corner: the circle of `236` and the exact corner (§17)

`FEWER-FACES-PROOFS.md` §17 (Z, BB) and its addendum (HH), the statements about the circle of `236`
and about exact corners.  The depth at a view `d` is `⟪·, d⟫` (`K`'s own metric); an **exact
corner** (`ExactCorner`) is a point set whose three axes at `1` are pairwise orthogonal (the
diagonal metric `diag (g_a, g_b, g_c)` in the corner frame, `g_a = ⟪e_a, e_a⟫` with
`e_a = x 0 − x 1`, `e_b = x 2 − x 1`, `e_c = x 6 − x 1`).  A 4-corner test *fails* when its
diagonals are weakly depth-separated (`Fails4`); a test that does not fail and has distinct
depths is unimodal (`QuadTest.isRupert`).

* **The circle identity (17.3 (c), every metric)** (`circle_vec`, `circle_depth` and the mirrors):
  `(1 + ω5) d_{T′(2,6)} − d_{S_2} = (1 + ω3)(x 2 − x 6)`, so
  `(1 + ω5)(z0 − z2)_{T′(2,6)} + (z2 − z0)_{S_2} = −(1 + ω3) ⟪x 2 − x 6, x 2 − x 0⟫`.
* **M3 (Theorem 17.7) in BB's off-corner form, at every metric** (`m3_not_both`, mirror
  `m3_not_both6`): if `z3 > z2` at `T′(2,6)`'s view, `z4 > λ z0 + (1 − λ) z6` at `S_2`'s view for
  some `λ ∈ [0, 1]`, and the angle of the triangle `026` at `2` is acute, then `T′(2,6)` (rim
  `(0, 2, 3, q)`) and `S_2` (rim `(0, 2, 6, 4)`) do not both fail.  At an exact corner in case C
  with `b3 ≥ 1` the three conditions hold (`m3_corner`; mirror `m3_corner6` with `c3 ≥ 1`).
* **One ratio on circle 2 (Lemma 17.14 (a))** (`fails4_circle2_iff`): at an exact corner, a test
  at the view `α e_a + β e_b` (`α > 0`) fails iff its rim fails in the pencil `ζ_ν = X_a + ν X_b`,
  `ν = β g_b / (α g_a)` (`PencilFails`).
* **Lemma 17.5 / Corollary 17.17 (closed forms)** (`pencil_0264`, `pencil_02x6`, `pencil_0234`)
  and **17.5 (b)** for `S_0` (`s0_fails_corner`).
* **M1 (Theorem 17.8)** (`m1_corner`): at an exact corner, `T′(2,6)` (rim `(0, 2, 6, 4)`) does not
  fail, or `S_0` (rim `(0, 2, 3, 6)`) does not fail, or WP_2's depth chain
  `z6 < z4 < z0 < z2` holds at a view `e_a + t e_b` with `t` in the face interval `(lo_f, ω3)`
  (case (a), or case (b) with `(H5)`).  The Cramer identities are `m1_link_a`, `m1_link_b`,
  `m3_link`.
* **The T′ pair (Corollary 17.17 (d) with the pair rule)** (`tpair_corner`): with both rims
  `(0, 2, 3, 4)`, `T′(0,6)` and `T′(2,6)` do not both fail when `m / ν34 < ω3 ω4`.
* **M3′ (Theorem 17.18)** (`m3prime_corner`): `S_6` with the rim `(0, 5, 3, 6)` against `T′(2,6)`,
  under (S′), (T′) and (R).
* **Rupert forms**: `QuadTest` bundles the hypotheses of a 4-corner test (rim, hidden points,
  middles, doubles, distinct depths, no horizontal double normal); `isRupert_of_two_tests` turns
  "not both fail" into a passage; `isRupert_m3` (every metric), `isRupert_m3_corner`,
  `isRupert_m3_corner6`, `isRupert_m3prime_corner`, `isRupert_m1_corner` (with Lemma W as a
  hypothesis), `isRupert_tpair_corner` and `isRupert_type24_Q` are the lemmas in Rupert form.

Not formalized here: WP as a Rupert item, Lemma W, L7, the arc criterion 17.16′ in general and
the radii 17.1′, 17.8′, 17.11, 17.12 (see `Type24WP.lean`); the face conditions of 17.6 (`lo_f`
is a parameter), the radius 17.20, and the exact-corner lemmas off the corner (only M3 is
stated at every metric here).
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Views on the circle of `236` and on the cap circles -/

/-! ### M3 at every metric (Theorem 17.7, BB's off-corner form) -/

/-! ### The exact corner -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

theorem oblX0_zero' : oblX0 x 0 = 1 := by
  simp only [oblX0]; exact div_self T.det_ne

theorem oblX6_six : oblX6 x 6 = 1 := by
  simp only [oblX6]; exact div_self T.det_ne

omit T in
theorem oblX0_two : oblX0 x 2 = 0 := by simp only [oblX0, vol3]; ring_nf

omit T in
theorem oblX0_six : oblX0 x 6 = 0 := by simp only [oblX0, vol3]; ring_nf

omit T in
theorem oblX2_zero' : oblX2 x 0 = 0 := by simp only [oblX2, vol3]; ring_nf

/-! ### One ratio on circle 2 (Lemma 17.14 (a)) and the closed forms (17.5, 17.17) -/

/-! ### The T′ pair (Corollary 17.17 (d), the pair rule) -/

end Type24

/-! ### Rupert forms -/

/-- **A 4-corner test** with the rim `(y, a, c, b)` at the view `u` (vertex crossing, edge
crossing or two faces without a common vertex), certified except for its depth pattern: the rim
is a strictly convex counterclockwise quadrilateral, every point of `V` other than the corners,
the middles `M` and the doubles `D` is strictly inside, the middles lie over sides of the rim
(Proposition 8.8, Lemma 17.15), the doubles over its corners (Theorem 8.9, Lemma 16.27′), the four
depths are distinct and the rim has no horizontal double normal. -/
def QuadTest (V : Finset ℝ³) (u y a c b : ℝ³) : Prop :=
  ∃ M D Wn : Finset ℝ³, u ≠ 0 ∧ y ∈ V ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ y ∉ M ∧ a ∉ M ∧ b ∉ M ∧
    c ∉ M ∧ 0 < det3 (a - y) (c - y) u ∧ 0 < det3 (c - a) (b - a) u ∧
    0 < det3 (b - c) (y - c) u ∧ 0 < det3 (y - b) (a - b) u ∧
    (∀ z ∈ V, z ∉ M → z ∉ D → z ≠ y → z ≠ a → z ≠ c → z ≠ b → EdgeHidden u y a c b z) ∧
    [⟪y, u⟫, ⟪a, u⟫, ⟪c, u⟫, ⟪b, u⟫].Nodup ∧
    (∀ m ∈ M, ∃ i : ZMod 4, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = quad y a c b i + s • (quad y a c b (i + 1) - quad y a c b i) + δ • u) ∧
    (∀ d ∈ D, ∃ i : ZMod 4, ∃ h : ℝ, h ≠ 0 ∧ d = quad y a c b i - h • u) ∧
    NoHDNAt Wn u ∧ y ∈ Wn ∧ a ∈ Wn ∧ c ∈ Wn ∧ b ∈ Wn

/-- A 4-corner test with the rim `(y, a, c, b)` in either orientation. -/
def QuadTest' (V : Finset ℝ³) (u y a c b : ℝ³) : Prop :=
  QuadTest V u y a c b ∨ QuadTest V u y b c a

end Minimality

end
