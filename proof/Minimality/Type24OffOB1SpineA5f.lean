module
public import MathlibSubset
public import Minimality.Type24ViewGen

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part f (job SPINEA5I)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5I.  The hypothesis `ZP : ⟪x 5 - x 1, d⟫ > 0` of `spa5_v1_up_geom`
is FALSE on locus points (SPINEA5H); it is replaced by the depth letters `w : z6 < z2` and `B : z0 < z5`
(`d = x 3 - x 6`, `z v = ⟪x v, d⟫`), both SAMPLED (4415 / 4415 exact locus points), not yet derived.
* `spa5_Q` (pure real, Lemma Q): facet signs at `x 1` (faces 0, 3, 7), `s > 0`, `w`, `B`:
  `z0 ≤ z1 → z1 < z2 ∨ z3 < z2`;
* `spa5_N02_Q`, `spa5_N24_Q`: the V1 rim clauses N02, N24 (under `L_up`) from Lemma Q;
* `spa5_cramer`, `spa5_abc`: the frame `x 1 - x 0 = a e4 + b e5 + c1 e6` and the sign facts from faces 0, 1, 2, 3, 7;
* `spa5_v1_up_geom'`: `spa5_v1_up_geom` with ZP replaced by `w` and `B`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}
open Minimality.LexCell Minimality.T24.ViewGen

set_option maxHeartbeats 1000000 in
theorem spa5_abc {a b c1 α β s t n4 n5 n6 k4 k5 k2 u1 u6 v3 v4 h0 h4 h5 h1 : ℝ}
    (hα : α < 0) (hβ : 0 < β) (ht : 0 < t)
    (hn4 : n4 < 0) (hn5 : n5 < 0) (hn6 : n6 < 0)
    (e0a : a * n4 + b * n5 + c1 * n6 = 0) (e0b : α * n4 + β * n5 = -n6)
    (hk4 : k4 < 0) (hk2 : k2 < 0) (e1a : a * k4 + b * k5 = 0) (e1b : α * k4 + β * k5 = k2)
    (hu1 : u1 < 0) (hu6 : u6 < 0) (e3 : u1 = c1 * u6)
    (hv3 : v3 < 0) (hv4 : v4 < 0) (e2 : v3 = s * v4)
    (hh0 : h0 < 0) (hh1 : h1 < 0)
    (e7a : α * (h4 - h0) + β * (h5 - h0) = 0) (e7b : -h0 = s * (h4 - h0) + t * (h5 - h0))
    (e7c : h1 - h0 = a * (h4 - h0) + b * (h5 - h0) + c1 * (-h0)) :
    0 < c1 ∧ 0 < s ∧ α * c1 < a ∧ b < β * c1 ∧ a * β - b * α < 0 ∧
      β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1)) < 0 := by
  have hc1 : 0 < c1 := by nlinarith only [mul_pos_of_neg_of_neg hu1 hu6, hu1, e3, hu6]
  have hs : 0 < s := by nlinarith only [mul_pos_of_neg_of_neg hv3 hv4, hv3, e2, hv4]
  have id0 : (a * β - b * α) * n4 = (b - β * c1) * n6 := by linear_combination β * e0a - b * e0b
  have id1 : (a * β - b * α) * k4 = -b * k2 := by linear_combination β * e1a - b * e1b
  have p1 : (a - α * c1) * n4 + (b - β * c1) * n5 = 0 := by linear_combination e0a - c1 * e0b
  have hQ : b - β * c1 < 0 := by
    by_contra hq
    push Not at hq
    have hb : 0 < b := by linarith only [mul_pos hβ hc1, hq, hβ, hc1]
    have i1 : (a * β - b * α) < 0 := by nlinarith only [mul_pos hb (neg_pos.2 hk2), id1, hb, hk2, hk4]
    nlinarith only [mul_nonneg hq (neg_nonneg.2 hn6.le), id0, hq, hn6, hn4, i1]
  have hAB : a * β - b * α < 0 := by
    have h1 : 0 < (a * β - b * α) * n4 := by rw [id0]; exact mul_pos_of_neg_of_neg hQ hn6
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos h hn4.le; linarith
  have hP : α * c1 < a := by
    have h1 := mul_pos_of_neg_of_neg hQ hn5
    by_contra h; push Not at h
    have h2 : a - α * c1 ≤ 0 := by linarith
    have := mul_nonneg_of_nonpos_of_nonpos h2 hn4.le
    linarith
  refine ⟨hc1, hs, hP, by linarith, hAB, ?_⟩
  have m4pos : 0 < h4 - h0 := by
    have h1 : 0 < β * (-h0) := mul_pos hβ (by linarith)
    have e : β * (-h0) = (h4 - h0) * (s * β - t * α) := by
      linear_combination β * e7b + t * e7a
    have hk : 0 < s * β - t * α := by have := add_pos (mul_pos hs hβ) (mul_pos ht (neg_pos.2 hα)); linarith
    rw [e] at h1
    by_contra hm; push Not at hm
    have := mul_nonpos_of_nonpos_of_nonneg hm hk.le
    exact absurd h1 (not_lt.2 this)
  have e : β * h1 = (h4 - h0) * (β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1))) := by
    linear_combination β * e7c + (b - (1 - c1) * t) * e7a - (1 - c1) * β * e7b
  by_contra hc
  push Not at hc
  have := mul_nonneg m4pos.le hc
  have := mul_neg_of_pos_of_neg hβ hh1
  linarith

theorem spa5_cramer {e4 e5 e6 v : ℝ³} (hK : det3 e4 e5 e6 ≠ 0) :
    ∃ a b c : ℝ, v = a • e4 + b • e5 + c • e6 := by
  refine ⟨det3 v e5 e6 / det3 e4 e5 e6, det3 e4 v e6 / det3 e4 e5 e6, det3 e4 e5 v / det3 e4 e5 e6, ?_⟩
  ext i
  have key : det3 e4 e5 e6 * v i = det3 v e5 e6 * e4 i + det3 e4 v e6 * e5 i + det3 e4 e5 v * e6 i := by
    fin_cases i <;>
    · simp only [det3_expand]
      simp
      ring
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  linarith

end Minimality.T24.OSpec
