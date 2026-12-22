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
