module

public import Minimality.TailLam2Neg
public import Minimality.Type24Z0
public import Minimality.Type24Regions
public import Minimality.Type24TailCerts
public import Minimality.RDispatch24
public import Minimality.ResidueRows

@[expose] public section

set_option autoImplicit false

namespace Minimality.HeadLeafR

open scoped Matrix RealInnerProductSpace
open Finset Minimality Minimality.TailFlipFacet Minimality.T24.ResidueRows Minimality.T24
  Minimality.T24.SAT Minimality.Frame Minimality.TailLam2Neg Minimality.T24.TailCerts Minimality.T24.Q45 Minimality.T24.Z0 Minimality.H21

/-- Step 1 (raw reals): `(1-r) a2 + r a6 = c R + f (W (a-1) - b p)` under the frame relation. -/
theorem lam2_id (p q r a b c d e f s t : ℝ)
    (h1 : p - 1 = s * (a - 1) + t * (d - 1)) (h2 : q = s * b + t * e) (h3 : r = s * c + t * f) :
    (1 - r) * (c * (d + e - 1) - (a + b - 1) * f)
      + r * ((a - 1) * (e * 1 - f * 0) - b * ((d - 1) * 1 - f * (-1)) + c * ((d - 1) * 0 - e * (-1)))
      = c * (p * e - (d - 1) * (q + r - 1)) + f * ((q + r - 1) * (a - 1) - b * p) := by
  have hp : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp h2 h3
  ring

/-- Step 2 (core). -/
theorem core (W p e c f b a d : ℝ) (hW : 0 < W) (hp : 0 < p) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) (hR : p * e - (d - 1) * W ≤ 0) (ha : a ≤ 1) :
    c * (p * e - (d - 1) * W) + f * (W * (a - 1) - b * p) < 0 := by
  nlinarith [mul_nonneg hc.le (neg_nonneg.2 hR), mul_pos hf (mul_pos hb hp),
    mul_nonneg hf.le (mul_nonneg hW.le (sub_nonneg.2 ha))]

theorem d_gt_one (W p e d : ℝ) (hW : 0 < W) (hp : 0 < p) (he : 0 < e)
    (hR : p * e - (d - 1) * W ≤ 0) : 1 < d := by
  by_contra h
  push Not at h
  nlinarith [mul_pos hp he, mul_nonneg hW.le (sub_nonneg.2 h)]

variable {x : Fin 7 → ℝ³}

theorem eo (hE : (frameE x 1 0 2 6).det ≠ 0) (v : Fin 7) :
    frameY x 1 0 2 6 v 0 = oblX0 x v ∧ frameY x 1 0 2 6 v 1 = oblX2 x v ∧
      frameY x 1 0 2 6 v 2 = oblX6 x v := by
  have := frameY_eq_obl hE v
  exact ⟨by simp [this], by simp [this], by simp [this]⟩

/-- Steps 1-4: leaf in frame literals plus `not Q45HalfHyp`. -/
theorem lam2_neg_of_R (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : 0 < omega3 x)
    (hQ : ¬ Q45HalfHyp F s t)
    (hR : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 5 1
      - (frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) ≤ 0) :
    (1 - frameY x 1 0 2 6 3 2) * aD (frameY x 1 0 2 6) 2
        + frameY x 1 0 2 6 3 2 * aD (frameY x 1 0 2 6) 6 < 0 := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  set Y := frameY x 1 0 2 6 with hY
  have hp : 0 < Y 3 0 := H.p30
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by
    have h := hC
    unfold omega3 at h
    rw [← (eo hE 3).1, ← (eo hE 3).2.1, ← (eo hE 3).2.2] at h
    exact (div_pos_iff_of_pos_right hp).1 h
  have hd : 1 < Y 5 0 := d_gt_one _ _ _ _ hW hp H.p51 hR
  have ha : Y 4 0 ≤ 1 := by
    by_contra h
    push Not at h
    apply hQ
    refine Reg.q45HalfPred_of_gt F ?_ ?_ s t hs ht (by linarith [H.hst]) hx3
    · rw [← (eo hE 4).1]; exact h
    · rw [← (eo hE 5).1]; exact hd
  have hx : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) := H.hx3
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e1 e2
  simp at e0 e1 e2
  have key := lam2_id (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t
    (by linarith) (by linarith) (by linarith)
  have eq : (1 - Y 3 2) * aD Y 2 + Y 3 2 * aD Y 6
      = (1 - Y 3 2) * (Y 4 2 * (Y 5 0 + Y 5 1 - 1) - (Y 4 0 + Y 4 1 - 1) * Y 5 2)
        + Y 3 2 * ((Y 4 0 - 1) * (Y 5 1 * 1 - Y 5 2 * 0) - Y 4 1 * ((Y 5 0 - 1) * 1 - Y 5 2 * (-1))
          + Y 4 2 * ((Y 5 0 - 1) * 0 - Y 5 1 * (-1))) := by
    unfold aD
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp
    ring
  rw [eq, key]
  exact core _ _ _ _ _ _ _ _ hW hp H.p42 H.p52 H.p41 hR ha

/-- Step 4: the head leaf. -/
theorem head_R_rupert (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : 0 < omega3 x) (hQ : ¬ Q45HalfHyp F s t) (hno : ¬ FacetCellF F)
    (hR : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 5 1
      - (frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) ≤ 0) :
    IsRupert (univ.image x) :=
  tail_lam2_neg_rupert F hs ht hx3 (frameE_det_ne_of_fac F) (lam2_neg_of_R F hs ht hx3 hC hQ hR) hno


/-- Satisfiability: an exact sampled head shape (fresh/M1.shapes, line 2) satisfies every frame-literal
hypothesis of `lam2_id`, `core`, `d_gt_one`; here `Lam_2 < 0` is checked by those lemmas. -/
example : ∃ p q r a b c d e f s t : ℝ,
    0 < p ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧ 0 < s ∧ 0 < t ∧ 0 < q + r - 1 ∧ a ≤ 1 ∧
    p * e - (d - 1) * (q + r - 1) ≤ 0 ∧
    p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f ∧
    (1 - r) * (c * (d + e - 1) - (a + b - 1) * f)
      + r * ((a - 1) * (e * 1 - f * 0) - b * ((d - 1) * 1 - f * (-1)) + c * ((d - 1) * 0 - e * (-1))) < 0 := by
  refine ⟨166729074437/200000000000, 139523922463/250000000000, 5006122085709/1000000000000,
    179891/200000, 52701/1000000, 857371/500000, 55541/50000, 89213/200000, 86443/200000,
    2684027/1000000, 186809/200000, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have key := lam2_id (166729074437/200000000000) (139523922463/250000000000)
    (5006122085709/1000000000000) (179891/200000) (52701/1000000) (857371/500000) (55541/50000)
    (89213/200000) (86443/200000) (2684027/1000000) (186809/200000)
    (by norm_num) (by norm_num) (by norm_num)
  have c1 := core (139523922463/250000000000 + 5006122085709/1000000000000 - 1)
    (166729074437/200000000000) (89213/200000) (857371/500000) (86443/200000) (52701/1000000)
    (179891/200000) (55541/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

end Minimality.HeadLeafR
