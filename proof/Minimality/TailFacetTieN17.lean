module

public import Minimality.TailFacetTieCS
public import Minimality.TailFacetTieZ8

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieN17

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.TailFacetTieWeak Minimality.TailFacetTieZ Minimality.TailFacetTieRes
  Minimality.Frame Minimality.TailFacetTieTau Minimality.ResidueRT246 Minimality.ResidueRWindow
  Minimality.TailFacetTieCS Minimality.TailK2Close

variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

/-- the level-0 view `w = (x0 - x1) + ω3 (x6 - x1)` -/
noncomputable def wN (x : Fin 7 → ℝ³) (o3 : ℝ) : ℝ³ := (x 0 - x 1) + o3 • (x 6 - x 1)

theorem fw (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, wN x o3⟫ = (F.f k (x 0) - F.f k (x 1)) + o3 * (F.f k (x 6) - F.f k (x 1)) := by
  unfold wN
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem w_f0 (F : S0xFac 9 s0x_S24 x) (ho : 0 < o3) : ⟪F.N 0, wN x o3⟫ < 0 := by
  rw [fw, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
  nlinarith [mul_pos ho (neg_pos.2 (F.neg 0 6 (by decide)))]

theorem w_f1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, wN x o3⟫ = 0 := by
  rw [fw, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

theorem w_f4 (F : S0xFac 9 s0x_S24 x) (ho : 0 < o3) : 0 < ⟪F.N 4, wN x o3⟫ := by
  rw [fw, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  nlinarith [neg_pos.2 (F.neg 4 1 (by decide))]

theorem w_f5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, wN x o3⟫ < 0 := by
  rw [fw, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
  linarith [F.neg 5 0 (by decide)]

theorem w_f2 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) : ⟪F.N 2, wN x o3⟫ < 0 := by
  have e := TailR0Cells.fac_eval_Yf F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e
  have e5 := h.e5
  have hc := h.pc5
  have key : Yf x 5 2 * ((F.f 2 (x 6) - F.f 2 (x 1)) - o5 * F.f 2 (x 1)) = 0 := by
    linear_combination (-1) * e + F.f 2 (x 1) * e5
  have k2 : F.f 2 (x 6) - F.f 2 (x 1) = o5 * F.f 2 (x 1) := by
    have := (mul_eq_zero.1 key).resolve_left hc.ne'
    linarith
  rw [fw, F.zero 2 0 (by decide), k2]
  have v := F.neg 2 1 (by decide)
  nlinarith [mul_pos (neg_pos.2 v) (sub_pos.2 h.p35)]

theorem f6_pure {p q d e f o3 h6 A60 A66 : ℝ}
    (E3 : h6 = p * A60 + q * h6 + 1 * A66) (E5 : h6 = d * A60 + e * h6 + f * A66)
    (hq : q = o3 * p) :
    (d - f * p) * (A60 + o3 * A66) = h6 * (1 - q) * (1 + o3 * d - e - f) := by
  subst hq
  linear_combination (f - o3 * d) * E3 + (-1 + o3 * p) * E5

theorem w_f6 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hq1 : 1 < Yf x 3 1) : ⟪F.N 6, wN x o3⟫ < 0 := by
  obtain ⟨E3, E5⟩ := fac6_evals F
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  rw [hr] at E3
  have core := f6_pure (p := Yf x 3 0) (q := Yf x 3 1) (d := Yf x 5 0) (e := Yf x 5 1)
    (f := Yf x 5 2) (o3 := o3) (h6 := -F.f 6 (x 1)) (A60 := F.f 6 (x 0) - F.f 6 (x 1))
    (A66 := F.f 6 (x 6) - F.f 6 (x 1)) E3 E5 hq
  have phi := phi5_pos F h hr
  have hA := Apos h
  have n1 := F.neg 6 1 (by decide)
  rw [fw]
  by_contra hc
  push Not at hc
  have : 0 ≤ (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * ((F.f 6 (x 0) - F.f 6 (x 1)) +
      o3 * (F.f 6 (x 6) - F.f 6 (x 1))) := mul_nonneg phi.le hc
  rw [core] at this
  nlinarith [mul_pos (mul_pos (neg_pos.2 n1) (sub_pos.2 hq1)) hA]

theorem w_f7 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) :
    ⟪F.N 7, wN x o3⟫ = 0 := by
  have e := TailR0Cells.fac_eval_Yf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide), hr] at e
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have hp := h.pa3
  have key : Yf x 3 0 * ((F.f 7 (x 0) - F.f 7 (x 1)) + o3 * (0 - F.f 7 (x 1))) = 0 := by
    rw [hq] at e
    linear_combination (-1) * e
  have := (mul_eq_zero.1 key).resolve_left hp.ne'
  rw [fw, F.zero 7 6 (by decide)]
  exact this

theorem w_f8 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hc : Yf x 4 2 ≤ 1) : 0 < ⟪F.N 8, wN x o3⟫ := by
  have e3 := TailR0Cells.fac_eval_Yf F 8 3
  have e4 := TailR0Cells.fac_eval_Yf F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide), hr] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have hp := h.pa3
  have v := neg_pos.2 (F.neg 8 1 (by decide))
  set v8 := F.f 8 (x 1) with hv8
  set u0 := F.f 8 (x 0) - v8 with hu0
  set u2 := F.f 8 (x 2) - v8 with hu2
  have r3 : Yf x 3 0 * (u0 + o3 * u2) = 0 := by
    rw [hq] at e3
    linear_combination (-1) * e3
  have r3' : u0 + o3 * u2 = 0 := (mul_eq_zero.1 r3).resolve_left hp.ne'
  have k4 : (Yf x 4 1 - o3 * Yf x 4 0) * u2 = (1 - Yf x 4 2) * (-v8) := by
    have : u0 = -(o3 * u2) := by linarith
    rw [this] at e4
    linear_combination (-1) * e4
  have hb := h.c3'
  have hu : u2 ≤ 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (sub_pos.2 hb) hn, mul_nonneg (sub_nonneg.2 hc) v.le]
  rw [fw]
  have : F.f 8 (x 0) - F.f 8 (x 1) = u0 := rfl
  rw [this, F.zero 8 6 (by decide)]
  nlinarith [mul_pos h.po3 v, mul_nonneg h.po3.le (neg_nonneg.2 hu)]

/-! ### L719a -/

def c0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem c0536_inj : Function.Injective c0536 := by decide

theorem cyc0536 : S0xCycUD s0x_S24 c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7} := by decide

theorem n17_rim (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hq1 : 1 < Yf x 3 1) (hc : Yf x 4 2 ≤ 1)
    (f3 : 0 < ⟪F.N 3, wN x o3⟫) (hA : ⟪x 0, wN x o3⟫ < ⟪x 6, wN x o3⟫)
    (hB : ⟪x 5, wN x o3⟫ < ⟪x 0, wN x o3⟫ ∨ ⟪x 5, wN x o3⟫ < ⟪x 3, wN x o3⟫) :
    Gen.LexAny F := by
  have f0 := w_f0 F h.po3
  have f1 := w_f1 (o3 := o3) F
  have f2 := w_f2 F h
  have f4 := w_f4 F h.po3
  have f5 := w_f5 (o3 := o3) F
  have f6 := w_f6 F h hr hq1
  have f7 := w_f7 F h hr
  have f8 := w_f8 F h hr hc
  have dn1 : LexPos3 (-⟪F.N 1, wN x o3⟫) (-⟪F.N 1, x 4 - x 6⟫) (-⟪F.N 1, x 1 - x 6⟫) := by
    right
    refine ⟨by rw [f1, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 1 6 (by decide)]
    linarith [F.neg 1 4 (by decide)]
  have dn7 : LexPos3 (-⟪F.N 7, wN x o3⟫) (-⟪F.N 7, x 4 - x 6⟫) (-⟪F.N 7, x 1 - x 6⟫) := by
    right
    refine ⟨by rw [f7, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide)]
    linarith [F.neg 7 4 (by decide)]
  have hA' : Minimality.GenQuad.LexClause (x 5) (x 6) (x 0) (x 3) (wN x o3) (x 4 - x 6) (x 1 - x 6) :=
    Or.inr (Or.inr (Or.inl (Or.inl (by show 0 < ⟪x 6, wN x o3⟫ - ⟪x 0, wN x o3⟫; linarith))))
  have hB' : Minimality.GenQuad.LexClause (x 0) (x 3) (x 5) (x 6) (wN x o3) (x 4 - x 6) (x 1 - x 6) := by
    rcases hB with hb | hb
    · exact Or.inl (Or.inl (by show 0 < ⟪x 0, wN x o3⟫ - ⟪x 5, wN x o3⟫; linarith))
    · exact Or.inr (Or.inr (Or.inl (Or.inl (by show 0 < ⟪x 3, wN x o3⟫ - ⟪x 5, wN x o3⟫; linarith))))
  exact closeW_k4 F c0536_inj cyc0536 (wN x o3) (x 4 - x 6) (x 1 - x 6)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact Or.inl f3
      · exact Or.inl f4
      · exact Or.inl f8)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact Or.inl (neg_pos.2 f0)
      · exact dn1
      · exact Or.inl (neg_pos.2 f2)
      · exact Or.inl (neg_pos.2 f5)
      · exact Or.inl (neg_pos.2 f6)
      · exact dn7)
    hA' hB'

/-! ### L719b -/

theorem hB_of_t {w : ℝ³} (hs : 0 < s) (ht1 : 1 ≤ t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz : 0 < ⟪x 4 - x 0, w⟫) :
    ⟪x 5, w⟫ < ⟪x 0, w⟫ ∨ ⟪x 5, w⟫ < ⟪x 3, w⟫ := by
  have Eq := congrArg (fun v => ⟪v, w⟫) hq
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at Eq hz
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h1), mul_pos hs hz]

theorem z4_gt_z0 (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1)
    (hc : Yf x 4 2 ≤ 1) {al be ga : ℝ} (hal : 0 ≤ al) (hbe : 0 ≤ be) (hab : 0 < al + be)
    (hrep : x 4 - x 0 = al • (-F.N 0) + be • F.N 8 + ga • F.N 7) :
    0 < ⟪x 4 - x 0, wN x o3⟫ := by
  have f0 := w_f0 F h.po3
  have f7 := w_f7 F h hr
  have f8 := w_f8 F h hr hc
  rw [hrep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_neg_left, f7]
  rcases hal.eq_or_lt with h0 | h0
  · subst h0
    have : 0 < be := by linarith
    nlinarith [mul_pos this f8]
  · nlinarith [mul_pos h0 (neg_pos.2 f0), mul_nonneg hbe f8.le]

end Minimality.TailFacetTieN17
