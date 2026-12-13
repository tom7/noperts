/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailCornerAP3
public import Minimality.TailQ45Loci2

@[expose] public section

/-!
# TailCornerAP4: A302 `r_clean` T3 multiplier, `TailDclsZeroCornerT3Resid4Open`, and (5a) corner kills

* **A302 Lemma 1 (`r_clean_nonneg`, `r_clean_eq`):**
  Combining `r46 >= 0` and `r04 >= 0` from `tailCornerAP2_c0264_r2` eliminates `g12` identically:
  `r * r46 + (1 - r) * r04 = b * (o4 * g01 + g11) >= 0`.
* **Closed-form T3 multiplier (`t3W1Clean`, `t3W2Clean`, `branch2_t3_clean_close`):**
  Uses `{v05, A40, r_clean}` (`t3SClean`, `t3RClean`) with the A302 Theorem 1 closed-form
  `(w1*, w2*)`, narrowing `TailCornerAP3.TailDclsZeroCornerT3Resid3Open` to
  `TailDclsZeroCornerT3Resid4Open` (`tailDclsZeroCornerT3Resid3_of_4`).
* **A302 (5a) corner identities (`corner_x3_sub_x4`, `corner_aD6_sub_aD2`,
  `corner_s4_far_eq_6`, `corner_s2_no_26`, `corner_s2_no_20`):**
  On `a = p, c = r`, `x 3 - x 4 = (q - b) • (x 2 - x 1)` and `t * (aD6 - aD2) = (p - 1) * (q - b)`,
  so on `(5a)` (`1 < p`), `F.f 3 (x 6) < F.f 3 (x 2)` (`v* = 6` in every S4 locus) and pairs
  `(2, 6)`, `(2, 0)` are impossible in every `S2` locus.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.TailCornerAP4

open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split
  Minimality.TailR0Cells Minimality.T24.Corner Minimality.TailCornerAP
  Minimality.TailCornerAP2 Minimality.TailCornerAP3 Minimality.TailQ45Loci2

variable {x : Fin 7 → ℝ³}

/-! ### 1. `r_clean = o4 * g01 + g11 >= 0` and closed-form `(w1*, w2*)` -/

/-- Exact A302 Lemma 1 combination identity eliminating `g12`. -/
theorem r_clean_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t)
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    Yf x 3 2 * (((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 4 - Yf x 6)) +
        (1 - Yf x 3 2) * (((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 4 - Yf x 0)) =
      Yf x 4 1 * (omega4 x * Gm x 0 1 + Gm x 1 1) := by
  have he4 : Yf x 4 0 + Yf x 4 2 - 1 = omega4 x * Yf x 4 1 := by
    rcases HeadLeafR.eo (frameE_det_ne_of_fac F) 4 with ⟨h0, h1, h2⟩
    unfold omega4; rw [← h0, ← h1, ← h2]; field_simp [C.facts.p41.ne']
  have hs : Gm x 0 1 = Gm x 1 0 := (congr_fun (congr_fun (Gm_symm x) 0) 1).symm
  have hs12 : Gm x 1 2 = Gm x 2 1 := (congr_fun (congr_fun (Gm_symm x) 1) 2).symm
  simp only [r2_Y, C.facts.hY0, C.facts.hY6, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply]
  rw [hap, hcr, ← hs, hs12]
  have h4 : Yf x 3 0 + Yf x 3 2 - 1 = omega4 x * Yf x 4 1 := by linarith
  linear_combination (Gm x 0 1) * h4

/-- `0 ≤ omega4 x * Gm x 0 1 + Gm x 1 1` on the corner (`a = p`, `c = r`, `r < 1`). -/
theorem r_clean_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1)
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hnot : ¬ IsRupert (univ.image x)) :
    0 ≤ omega4 x * Gm x 0 1 + Gm x 1 1 := by
  have h2 := (tailCornerAP2_c0264_r2 C hr1 hap hcr hnot).2
  have he4 : Yf x 4 0 + Yf x 4 2 - 1 = omega4 x * Yf x 4 1 := by
    rcases HeadLeafR.eo (frameE_det_ne_of_fac F) 4 with ⟨h0, h1, h2'⟩
    unfold omega4; rw [← h0, ← h1, ← h2']; field_simp [C.facts.p41.ne']
  have h4 : (Yf x 3 0 + Yf x 3 2 - 1) * Gm x 0 1 + Yf x 4 1 * Gm x 1 1 =
      Yf x 4 1 * (omega4 x * Gm x 0 1 + Gm x 1 1) := by
    have h4' : Yf x 3 0 + Yf x 3 2 - 1 = omega4 x * Yf x 4 1 := by linarith
    rw [h4']; ring
  rw [h4] at h2
  exact (mul_nonneg_iff_of_pos_left C.facts.p41).1 h2

/-- Clean T3 `S` matrix using `{v05, A40, r_clean}`. -/
noncomputable def t3SClean (x : Fin 7 → ℝ³) : Fin 3 → Fin 3 → ℝ :=
  ![Yf x 0 - Yf x 5, Yf x 4 - Yf x 0, ![omega4 x, 1, 0]]

/-- Clean T3 `R` matrix using `{v05, A40, r_clean}`. -/
noncomputable def t3RClean (x : Fin 7 → ℝ³) : Fin 3 → Fin 3 → ℝ :=
  ![v47_Y x, rA_Y x, r2_Y]

/-- Closed-form optimal `w1*` of A302 Theorem 1. -/
noncomputable def t3W1Clean (x : Fin 7 → ℝ³) (s t : ℝ) : ℝ :=
  let p := Yf x 3 0
  let r := Yf x 3 2
  let b := Yf x 4 1
  let d := Yf x 5 0
  let e := Yf x 5 1
  let f := Yf x 5 2
  let o4 := omega4 x
  let W := Yf x 3 1 + r - 1
  let v1 := b * (p + W)
  let v2 := W * (Yf x 4 0 + Yf x 4 2 - 1) - b * p
  let w_lo := (1 - s) * (p + b + r - 1) / t
  let denom_top := r * W - b * p
  let w_top := b * (e * (o4 * W - p) + (1 - d) * (p + W)) / denom_top
  let w_m5 := (e * v2 + f * v1) / (r * W)
  if w_m5 < w_top then
    max w_m5 ((w_lo + w_top) / 2)
  else
    let A := 4 * (denom_top / o4) * f * v2
    let C := r * W
    w_top - (A / (2 * C ^ 2) - (w_m5 - w_top))

/-- Closed-form optimal `w2*(w1) = max 0 (-m3_a(w1) / o4)` of A302 Theorem 1. -/
noncomputable def t3W2Clean (x : Fin 7 → ℝ³) (w1 : ℝ) : ℝ :=
  let p := Yf x 3 0
  let b := Yf x 4 1
  let W := Yf x 3 1 + Yf x 3 2 - 1
  let v0 := p * (Yf x 4 0 + b + Yf x 4 2 - 1)
  let v1 := b * (p + W)
  let m3_a := (1 - Yf x 5 0) * v1 - Yf x 5 1 * v0 + w1 * ((Yf x 4 0 - 1) * W + b * p)
  max 0 (-m3_a / omega4 x)

/-- T3 closer using `{v05, A40, r_clean}`. -/
theorem branch2_t3_clean_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 ≤ LamD (Yf x))
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x)
    (hnot : ¬ IsRupert (univ.image x))
    (hrA_neg : ∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0)
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hok : OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3SClean x) (t3RClean x) ![1, w1, w2])) :
    False := by
  have hE := frameE_det_ne_of_fac F
  have hv05 : 0 ≤ ((Gm x) *ᵥ v47_Y x) ⬝ᵥ (Yf x 0 - Yf x 5) := by
    simpa [cI1] using tailCornerAP2_c0536_v47 C hr1 hD hL hap hcr hL2 hnot (0, 1) (by decide)
  have hrclean := r_clean_nonneg C hr1 hap hcr hnot
  have hA04 : ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 0 - Yf x 4) ≤ 0 := by
    simpa [cI2] using hrA_neg (0, 3) (by decide)
  have hs : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    simpa using (congr_fun (congr_fun (Gm_symm x) i) j).symm
  have h01 : Gm x 0 1 ≤ 0 := by simpa [Gm] using C.hGo 0 1 (by decide)
  have h02 : Gm x 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have h12 : Gm x 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < OffBandDepths.pr (Gm x) w w := by
    intro w hw
    have h := Gm_pd hE w hw
    simpa [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hrow : ∀ i, 0 ≤ (![1, w1, w2] : Fin 3 → ℝ) i * OffBandDepths.pr (Gm x) (t3SClean x i) (t3RClean x i) := by
    intro i
    have hpr_eq : ∀ u v : Fin 3 → ℝ, OffBandDepths.pr (Gm x) u v = ((Gm x) *ᵥ v) ⬝ᵥ u := by
      intro u v
      simp only [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hs 1 0, hs 2 0, hs 2 1]
      ring
    rcases i with ⟨i, hi⟩
    interval_cases i
    · have hi0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl
      rw [hi0]
      simp only [t3SClean, t3RClean, Matrix.cons_val_zero, one_mul, hpr_eq]
      exact hv05
    · have hi1 : (⟨1, hi⟩ : Fin 3) = 1 := rfl
      rw [hi1]
      simp only [t3SClean, t3RClean, Matrix.cons_val_one, Matrix.cons_val_zero, hpr_eq]
      have hneg : 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 4 - Yf x 0) := by
        have : ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 4 - Yf x 0) = -(((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 0 - Yf x 4)) := by
          simp [dotProduct, Fin.sum_univ_three]; ring
        linarith
      exact mul_nonneg hw1 hneg
    · have hi2 : (⟨2, hi⟩ : Fin 3) = 2 := rfl
      rw [hi2]
      simp only [t3SClean, t3RClean, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hpr_eq]
      have hval : ((Gm x) *ᵥ r2_Y) ⬝ᵥ ![omega4 x, 1, 0] = omega4 x * Gm x 0 1 + Gm x 1 1 := by
        simp only [r2_Y, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [hs 1 0]
        ring
      rw [hval]
      exact mul_nonneg hw2 hrclean
  exact OffBandT2Cert.close_of_dualOK hs h01 h02 h12 hpd (t3SClean x) (t3RClean x) ![1, w1, w2] hrow hok

/-- Narrowed `TailDclsZeroCornerT3Resid3Open` adding the single closed-form `r_clean` witness. -/
def TailDclsZeroCornerT3Resid4Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      Yf x 3 0 ≤ 1 →
      ¬ IsRupert (univ.image x) →
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Zero x, t3W2Zero x]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Half x s t, t3W2Half x s t]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.998, t3W2Bal x (t3W1Frac x s t 0.998) 0.999]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.99, t3W2Bal x (t3W1Frac x s t 0.99) 0.999]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.95, t3W2Bal x (t3W1Frac x s t 0.95) 0.995]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.85, t3W2Bal x (t3W1Frac x s t 0.85) 0.99]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Frac x s t 0.70, t3W2Bal x (t3W1Frac x s t 0.70) 0.99]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3SClean x) (t3RClean x)
          ![1, max 0 (t3W1Clean x s t), t3W2Clean x (max 0 (t3W1Clean x s t))]) →
      False

theorem tailDclsZeroCornerT3Resid3_of_4
    (hRes4 : TailDclsZeroCornerT3Resid4Open) :
    TailDclsZeroCornerT3Resid3Open := by
  intro x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg hok1 hok2 hok3 hok4 hok5 hok6 hok7
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  by_cases hokC : OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3SClean x) (t3RClean x)
      ![1, max 0 (t3W1Clean x s t), t3W2Clean x (max 0 (t3W1Clean x s t))])
  · exact branch2_t3_clean_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
      (le_max_left _ _) (le_max_left _ _) hokC
  · exact hRes4 x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg
      hok1 hok2 hok3 hok4 hok5 hok6 hok7 hokC

/-! ### 2. A302 (5a) corner identities and `S4`/`S2` kills (`a = p > 1`, `c = r`) -/

/-- On the corner (`a = p`, `c = r`), `Yf x 3 - Yf x 4 = (q - b) • (Yf x 2 - Yf x 1)`. -/
theorem corner_Yf3_sub_Yf4 (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    Yf x 3 - Yf x 4 = ![0, Yf x 3 1 - Yf x 4 1, 0] := by
  ext i; fin_cases i <;> simp [hap, hcr]

/-- On the corner (`a = p`, `c = r`), `t * (aD6 - aD2) = (p - 1) * (q - b)`. -/
theorem corner_aD6_sub_aD2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    t * (aD (Yf x) 6 - aD (Yf x) 2) = (Yf x 3 0 - 1) * (Yf x 3 1 - Yf x 4 1) := by
  have hqa : Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
    have h := congrFun C.facts.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C.facts.hY0,
      Matrix.cons_val_zero] at h
    linarith
  have hqb : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congrFun C.facts.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C.facts.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h
    linarith
  have hqc : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congrFun C.facts.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C.facts.hY0] at h
    have h0 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := by norm_num
    rw [h0] at h; linarith
  rw [hap] at hqa
  rw [hcr] at hqc
  unfold aD
  simp only [C.facts.hY0, C.facts.hY2, C.facts.hY6, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, hap, hcr]
  linear_combination -(Yf x 3 0 - 1) * hqb - (Yf x 3 0 - 1) * hqc + (Yf x 4 1 + Yf x 3 2) * hqa

/-- On `(5a)` (`a = p > 1`, `c = r`), `aD2 < aD6`, so `F.f 3 (x 6) < F.f 3 (x 2)` (`v* = 6`). -/
theorem corner_s4_far_eq_6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hp1 : 1 < Yf x 3 0) :
    aD (Yf x) 2 < aD (Yf x) 6 := by
  have hqb : Yf x 4 1 < Yf x 3 1 := by
    have hq := C.hq1
    have hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
      have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
      have h := C.hg
      rw [ResidueRWindow.gdet_unfold B] at h
      linarith
    rw [hap, hcr] at hg
    nlinarith [C.facts.p30, C.facts.p32, C.facts.p41]
  have hid := corner_aD6_sub_aD2 C hap hcr
  have hrhs : 0 < t * (aD (Yf x) 6 - aD (Yf x) 2) := by
    rw [hid]; exact mul_pos (sub_pos.2 hp1) (sub_pos.2 hqb)
  have hsub := (mul_pos_iff_of_pos_left C.ht).1 hrhs
  linarith

/-- On `(5a)` (`a = p > 1`, `c = r`), `(2, 6)` is impossible in any `S2` locus: `⟪x 2 - x 6, x 3 - x 4⟫ ≠ 0`. -/
theorem corner_s2_no_26 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hqb : Yf x 4 1 < Yf x 3 1) :
    ⟪x 2 - x 6, x 3 - x 4⟫ ≠ 0 := by
  rw [x3_sub_x4_eq C hap hcr, real_inner_smul_right]
  have h1 : ⟪x 2 - x 6, x 2 - x 1⟫ = Gm x 1 1 - Gm x 1 2 := by
    have hsub : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [hsub, inner_sub_left]
    simp [Gm, CoverOB1.frameGram]
    rw [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  have hg11 : 0 < Gm x 1 1 := by
    have hpd := Gm_pd (frameE_det_ne_of_fac F) ![0, 1, 0] (fun h => by simpa using congr_fun h 1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hpd
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 1⟫ := by linarith
  exact mul_ne_zero (sub_ne_zero.2 hqb.ne') hpos.ne'

/-- On `(5a)` (`a = p > 1`, `c = r`), `(2, 0)` is impossible in any `S2` locus: `⟪x 2 - x 0, x 3 - x 4⟫ ≠ 0`. -/
theorem corner_s2_no_20 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hqb : Yf x 4 1 < Yf x 3 1) :
    ⟪x 2 - x 0, x 3 - x 4⟫ ≠ 0 := by
  rw [x3_sub_x4_eq C hap hcr, real_inner_smul_right]
  have h1 : ⟪x 2 - x 0, x 2 - x 1⟫ = Gm x 1 1 - Gm x 0 1 := by
    have hsub : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [hsub, inner_sub_left]
    simp [Gm, CoverOB1.frameGram]
  have hg11 : 0 < Gm x 1 1 := by
    have hpd := Gm_pd (frameE_det_ne_of_fac F) ![0, 1, 0] (fun h => by simpa using congr_fun h 1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hpd
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm] using C.hGo 0 1 (by decide)
  have hpos : 0 < ⟪x 2 - x 0, x 2 - x 1⟫ := by linarith
  exact mul_ne_zero (sub_ne_zero.2 hqb.ne') hpos.ne'

end Minimality.TailCornerAP4
