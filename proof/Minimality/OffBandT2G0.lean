module

public import Minimality.OffBandT2Free
public import Minimality.OffBandT2Cert
public import Minimality.OffBandT2Lin

@[expose] public section

/-!
# s609: the G0 linear basis cell of the off-band tie T2

Rows `A 0, D1 1, D4 2, M4 3, L2 4, L5 5, L8 6, P4 7`; `G0 = {A, L2, Lab, P4}`, tight `(m00, m22, m12)`,
sign `-1`; `Lab = L5` (`Γ46 ≤ 0`, columns `0 4 5 7`) or `L8` (`Γ46 > 0`, columns `0 4 6 7`).
Cramer multipliers (sign `-1`), `bepG = r(e-1) - f(q-1)`, `q2G = f(r-f)(q-b) + (r-c) bepG`:
`OffBandT2Lin.lamC L2 = f p (r-c)^2 v`, `OffBandT2Lin.lamC P4 = f p (r-c)(r-f) v`, `OffBandT2Lin.lamC Lab = f p q2G`, with `v = bepG` (L5) or `v = b` (L8).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2G0

open Minimality.OffBandDepths Minimality.OffBandT2Cert Minimality.OffBandT2Lin

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

def colsA : Fin 4 → Fin 8 := ![0, 4, 5, 7]
def colsB : Fin 4 → Fin 8 := ![0, 4, 6, 7]
def tightG : Fin 3 → Fin 6 := ![0, 2, 5]

/-- `bepG = r(e-1) - f(q-1)` (= `-be`). -/
def bepG (x : Sh) : ℝ := x.r * (x.e - 1) - x.f * (x.q - 1)

/-- `q2G = f(r-f)(q-b) + (r-c) bepG`. -/
def q2G (x : Sh) : ℝ := x.f * (x.r - x.f) * (x.q - x.b) + (x.r - x.c) * bepG x

theorem lamA1 (x : Sh) : OffBandT2Lin.lamC x colsA tightG (-1) 1 = x.f * x.p * (x.r - x.c) ^ 2 * bepG x := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv bepG
  rw [Matrix.det_fin_three]
  simp [eC, colsA, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

theorem lamA2 (x : Sh) : OffBandT2Lin.lamC x colsA tightG (-1) 2 = x.f * x.p * q2G x := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv q2G bepG
  rw [Matrix.det_fin_three]
  simp [eC, colsA, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

theorem lamA3 (x : Sh) :
    OffBandT2Lin.lamC x colsA tightG (-1) 3 = x.f * x.p * ((x.r - x.c) * (x.r - x.f)) * bepG x := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv bepG
  rw [Matrix.det_fin_three]
  simp [eC, colsA, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

theorem lamB1 (x : Sh) : OffBandT2Lin.lamC x colsB tightG (-1) 1 = x.f * x.p * (x.r - x.c) ^ 2 * x.b := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv
  rw [Matrix.det_fin_three]
  simp [eC, colsB, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

theorem lamB2 (x : Sh) : OffBandT2Lin.lamC x colsB tightG (-1) 2 = x.f * x.p * q2G x := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv q2G bepG
  rw [Matrix.det_fin_three]
  simp [eC, colsB, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

theorem lamB3 (x : Sh) :
    OffBandT2Lin.lamC x colsB tightG (-1) 3 = x.f * x.p * ((x.r - x.c) * (x.r - x.f)) * x.b := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv
  rw [Matrix.det_fin_three]
  simp [eC, colsB, tightG, cfG, t2S, t2R, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  ring

/-- `Γ46 ≤ 0` forces `bepG > 0`. -/
theorem bep_pos (x : Sh) (hx : T2F x) (hg : gam x ≤ 0) : 0 < bepG x := by
  by_contra h
  push Not at h
  have h1 := mul_pos hx.hb hx.hf1
  have h2 := mul_nonneg hx.hac (neg_nonneg.2 h)
  have : gam x = x.b * (x.d * x.r - x.f * x.p) - (x.a + x.c - 1) * bepG x := by
    simp only [gam, bepG]; ring
  nlinarith

theorem q2_nonneg_a (x : Sh) (hx : T2F x) (hf : 0 < x.f) (hfr : x.f ≤ x.r) (hg : gam x ≤ 0) :
    0 ≤ q2G x := by
  have hb := bep_pos x hx hg
  unfold q2G
  have := hx.hbq; have := hx.hcr
  have h1 : 0 ≤ x.f * (x.r - x.f) * (x.q - x.b) :=
    mul_nonneg (mul_nonneg hf.le (sub_nonneg.2 hfr)) (sub_nonneg.2 hx.hbq)
  have h2 : 0 ≤ (x.r - x.c) * bepG x := mul_nonneg (sub_nonneg.2 hx.hcr) hb.le
  linarith

/-- The cell `G0a` (label `L5`, `Γ46 ≤ 0`). -/
def G0aCond (x : Sh) : Prop :=
  gam x ≤ 0 ∧ 0 ≤ OffBandT2Lin.lamC x colsA tightG (-1) 0 ∧ OffBandT2Lin.mC x colsA tightG (-1) 1 < 0 ∧
    0 ≤ OffBandT2Lin.mC x colsA tightG (-1) 3 ∧ 0 ≤ OffBandT2Lin.mC x colsA tightG (-1) 4

/-- The cell `G0b` (label `L8`, `Γ46 > 0`). -/
def G0bCond (x : Sh) : Prop :=
  0 < gam x ∧ 0 ≤ OffBandT2Lin.lamC x colsB tightG (-1) 0 ∧ OffBandT2Lin.mC x colsB tightG (-1) 1 < 0 ∧
    0 ≤ OffBandT2Lin.mC x colsB tightG (-1) 3 ∧ 0 ≤ OffBandT2Lin.mC x colsB tightG (-1) 4

theorem linCell_G0a (x : Sh) (hx : T2F x) (hf : 0 < x.f) (hfr : x.f ≤ x.r) (h : G0aCond x) :
    LinCell x colsA tightG (-1) := by
  obtain ⟨hg, hA, h1, h3, h4⟩ := h
  have hbe := bep_pos x hx hg
  have hq := q2_nonneg_a x hx hf hfr hg
  have e0 : OffBandT2Lin.mC x colsA tightG (-1) 0 = 0 := OffBandT2Lin.mC_tight x colsA tightG (-1) 0
  have e2 : OffBandT2Lin.mC x colsA tightG (-1) 2 = 0 := OffBandT2Lin.mC_tight x colsA tightG (-1) 1
  have e5 : OffBandT2Lin.mC x colsA tightG (-1) 5 = 0 := OffBandT2Lin.mC_tight x colsA tightG (-1) 2
  have hfp : 0 ≤ x.f * x.p := mul_nonneg hf.le hx.hp.le
  have hrc : 0 ≤ x.r - x.c := sub_nonneg.2 hx.hcr
  have hrf : 0 ≤ x.r - x.f := sub_nonneg.2 hfr
  refine ⟨fun _ _ => hg, fun j hj => ?_, fun j => ?_, ?_⟩
  · fin_cases j <;> simp [colsA] at hj
  · fin_cases j
    · exact hA
    · show 0 ≤ OffBandT2Lin.lamC x colsA tightG (-1) 1
      rw [lamA1]; exact mul_nonneg (mul_nonneg hfp (sq_nonneg _)) hbe.le
    · show 0 ≤ OffBandT2Lin.lamC x colsA tightG (-1) 2
      rw [lamA2]; exact mul_nonneg hfp hq
    · show 0 ≤ OffBandT2Lin.lamC x colsA tightG (-1) 3
      rw [lamA3]; exact mul_nonneg (mul_nonneg hfp (mul_nonneg hrc hrf)) hbe.le
  · exact ⟨e0.le, h1.le, e2.le, Or.inr (Or.inl h1), h3, h4, e5.ge⟩

theorem linCell_G0b (x : Sh) (hx : T2F x) (hf : 0 < x.f) (hfr : x.f ≤ x.r) (hq : 0 ≤ q2G x)
    (h : G0bCond x) : LinCell x colsB tightG (-1) := by
  obtain ⟨hg, hA, h1, h3, h4⟩ := h
  have e0 : OffBandT2Lin.mC x colsB tightG (-1) 0 = 0 := OffBandT2Lin.mC_tight x colsB tightG (-1) 0
  have e2 : OffBandT2Lin.mC x colsB tightG (-1) 2 = 0 := OffBandT2Lin.mC_tight x colsB tightG (-1) 1
  have e5 : OffBandT2Lin.mC x colsB tightG (-1) 5 = 0 := OffBandT2Lin.mC_tight x colsB tightG (-1) 2
  have hfp : 0 ≤ x.f * x.p := mul_nonneg hf.le hx.hp.le
  have hrc : 0 ≤ x.r - x.c := sub_nonneg.2 hx.hcr
  have hrf : 0 ≤ x.r - x.f := sub_nonneg.2 hfr
  refine ⟨fun j hj => ?_, fun _ _ => hg, fun j => ?_, ?_⟩
  · fin_cases j <;> simp [colsB] at hj
  · fin_cases j
    · exact hA
    · show 0 ≤ OffBandT2Lin.lamC x colsB tightG (-1) 1
      rw [lamB1]; exact mul_nonneg (mul_nonneg hfp (sq_nonneg _)) hx.hb.le
    · show 0 ≤ OffBandT2Lin.lamC x colsB tightG (-1) 2
      rw [lamB2]; exact mul_nonneg hfp hq
    · show 0 ≤ OffBandT2Lin.lamC x colsB tightG (-1) 3
      rw [lamB3]; exact mul_nonneg (mul_nonneg hfp (mul_nonneg hrc hrf)) hx.hb.le
  · exact ⟨e0.le, h1.le, e2.le, Or.inr (Or.inl h1), h3, h4, e5.ge⟩

/-- **Cell G0**: `T2F` + `0 < f < r` (+ `q2G ≥ 0` on `Γ46 > 0`) + the cell conditions are contradictory. -/
theorem cellG0_false (x : Sh) (hx : T2F x) (hf : 0 < x.f) (hfr : x.f ≤ x.r)
    (hq : 0 < gam x → 0 ≤ q2G x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6))
    (h : G0aCond x ∨ G0bCond x) : False := by
  rcases h with h | h
  · exact linCell_false x hs h01 h02 h12 hpd hrow hL5 hL8 _ _ _ (linCell_G0a x hx hf hfr h)
  · exact linCell_false x hs h01 h02 h12 hpd hrow hL5 hL8 _ _ _
      (linCell_G0b x hx hf hfr (hq h.1) h)


/-! ### `f ≤ r` on `Γ46 ≤ 0` (identity `id_lam`) -/

/-- `W (r - f) ha2 = r d5 a1 + bep Lam2` gives `f ≤ r` when `bep ≥ 0`, `Lam2 ≥ 0`
(so on `Γ46 ≤ 0`, where `bep > 0`). -/
theorem f_le_r_of_bep {a b c d e f s t : ℝ}
    (hW : 0 < (s*b + t*e) + (s*c + t*f) - 1)
    (hr : 0 ≤ s*c + t*f)
    (ha2 : 0 < (c-1)*(d+e-1) - f*(a+b) + d + e + f - 1)
    (ha1 : 0 ≤ c*e - b*f)
    (hd5 : 0 ≤ (d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) -
      ((1 + s*(a-1) + t*(d-1))*(e-1) - d*((s*b + t*e)-1)))
    (hbe : 0 ≤ (s*c + t*f)*(e-1) - f*((s*b + t*e)-1))
    (hL : 0 ≤ Minimality.OffBandT2Guards.lam589 a b c d e f s t) : f ≤ s*c + t*f := by
  have h := Minimality.OffBandT2Guards.id_lam (a := a) (b := b) (c := c) (d := d) (e := e)
    (f := f) (s := s) (t := t)
  simp only at h
  by_contra hn
  push Not at hn
  have h1 : (s*c + t*f) - f < 0 := by linarith
  have h2 : ((s*b + t*e) + (s*c + t*f) - 1) * ((s*c + t*f) - f) *
      ((c-1)*(d+e-1) - f*(a+b) + d + e + f - 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hW h1) ha2
  have h3 : 0 ≤ (s*c + t*f) * ((d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) -
      ((1 + s*(a-1) + t*(d-1))*(e-1) - d*((s*b + t*e)-1))) * (c*e - b*f) +
      ((s*c + t*f)*(e-1) - f*((s*b + t*e)-1)) * Minimality.OffBandT2Guards.lam589 a b c d e f s t :=
    add_nonneg (mul_nonneg (mul_nonneg hr hd5) ha1) (mul_nonneg hbe hL)
  nlinarith [h, h2, h3]

/-! ### Non-vacuity -/

noncomputable def wA : Sh :=
  ⟨368/1000, 475/100, 276/100, 932/1000, 23/100, 102/100, 837/1000, 146/100, 117/1000⟩
noncomputable def wB : Sh :=
  ⟨508/1000, 2843/1000, 13824/1000, 946/1000, 121/1000, 1505/1000, 983/1000, 1147/1000, 62/100⟩

theorem wA_T2F : T2F wA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [wA]
theorem wB_T2F : T2F wB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [wB]

theorem wA_l0 : 0 ≤ OffBandT2Lin.lamC wA colsA tightG (-1) 0 := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv; rw [Matrix.det_fin_three]
  norm_num [eC, colsA, tightG, wA, cfG, t2S, t2R, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wA_m1 : OffBandT2Lin.mC wA colsA tightG (-1) 1 < 0 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsA, tightG, wA, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wA_m3 : 0 ≤ OffBandT2Lin.mC wA colsA tightG (-1) 3 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsA, tightG, wA, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wA_m4 : 0 ≤ OffBandT2Lin.mC wA colsA tightG (-1) 4 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsA, tightG, wA, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wB_l0 : 0 ≤ OffBandT2Lin.lamC wB colsB tightG (-1) 0 := by
  unfold OffBandT2Lin.lamC OffBandT2Lin.cofv; rw [Matrix.det_fin_three]
  norm_num [eC, colsB, tightG, wB, cfG, t2S, t2R, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wB_m1 : OffBandT2Lin.mC wB colsB tightG (-1) 1 < 0 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsB, tightG, wB, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wB_m3 : 0 ≤ OffBandT2Lin.mC wB colsB tightG (-1) 3 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsB, tightG, wB, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]
theorem wB_m4 : 0 ≤ OffBandT2Lin.mC wB colsB tightG (-1) 4 := by
  unfold OffBandT2Lin.mC mOf OffBandT2Lin.lamC OffBandT2Lin.cofv
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsB, tightG, wB, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

/-- Non-vacuity of `G0aCond` (with `T2F`, `0 < f ≤ r`): exact shape rounded from the s605 sample
`F5_0_2765`. -/
theorem g0a_witness : T2F wA ∧ 0 < wA.f ∧ wA.f ≤ wA.r ∧ G0aCond wA :=
  ⟨wA_T2F, by norm_num [wA], by norm_num [wA],
    by norm_num [gam, wA], wA_l0, wA_m1, wA_m3, wA_m4⟩

/-- Non-vacuity of `G0bCond` (with `T2F`, `0 < f ≤ r`, `Q2 ≥ 0`): rounded from `F5_0_34341`. -/
theorem g0b_witness : T2F wB ∧ 0 < wB.f ∧ wB.f ≤ wB.r ∧ 0 ≤ q2G wB ∧ G0bCond wB :=
  ⟨wB_T2F, by norm_num [wB], by norm_num [wB], by norm_num [q2G, bepG, wB],
    by norm_num [gam, wB], wB_l0, wB_m1, wB_m3, wB_m4⟩

end Minimality.OffBandT2G0
