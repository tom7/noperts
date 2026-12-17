module

public import Minimality.SpinFacts

@[expose] public section

/-!
# SpinCuts2: pinch hard core spin corollaries without `Z > 0` and without `P0 < 0` (Carbon A608).

* `ac_pos`: `A0 + C0 > 0` is universal (`(J - Z) / (V K46)`; `J > Z` is `T.lt046` at `v = 5`).
* `class11'`: class (11) needs only `z4 < z3` (no `P0`, no quad identity).
* `cuts'`: the three cuts plus `c3'`, `(m6 - P3)(B - z4) < (z3 - B)(P4 - m6)`, in place of `P0 < 0`.
-/

set_option autoImplicit false

namespace Minimality.SpinCuts2

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree
  Minimality.PinchS Minimality.SpinCuts Minimality.SpinBridgeA14 Minimality.SpinFacts Minimality.T24 Minimality.T24.Sym
open scoped RealInnerProductSpace

/-- Class (11) without `P0` and without the quad identity: only `z4 < z3` is used. -/
theorem class11' {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 : ℝ}
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4) (hz3 : z4 < z3) :
    ∃ h T : ℝ, 0 < h ∧ Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T := by
  set τ := (L4 + P4) / 2 with hτ
  have hev : ∀ᶠ h : ℝ in nhds 0, 0 < z4 + h * τ ∧ z4 + h * τ < E ∧ B + h * m6 < z4 + h * τ ∧
      B + h * L6 < z4 + h * τ ∧ z4 + h * τ < z5 + h * P5 ∧ z4 + h * τ < z5 + h * U5 ∧
      z4 + h * τ < z3 + h * P3 := by
    have c : ∀ g : ℝ → ℝ, Continuous g → ∀ k : ℝ, g 0 < k → ∀ᶠ h : ℝ in nhds 0, g h < k := by
      intro g hg k hk
      exact (hg.continuousAt (x := 0)).eventually (gt_mem_nhds hk)
    have c' : ∀ g : ℝ → ℝ, Continuous g → ∀ k : ℝ, k < g 0 → ∀ᶠ h : ℝ in nhds 0, k < g h := by
      intro g hg k hk
      exact (hg.continuousAt (x := 0)).eventually (lt_mem_nhds hk)
    have e1 := c' (fun h => z4 + h * τ) (by fun_prop) 0 (by linarith)
    have e2 := c (fun h => z4 + h * τ) (by fun_prop) E (by linarith)
    have e3 := c (fun h => B + h * m6 - (z4 + h * τ)) (by fun_prop) 0 (by linarith)
    have e4 := c (fun h => B + h * L6 - (z4 + h * τ)) (by fun_prop) 0 (by linarith)
    have e5 := c (fun h => z4 + h * τ - (z5 + h * P5)) (by fun_prop) 0 (by linarith)
    have e6 := c (fun h => z4 + h * τ - (z5 + h * U5)) (by fun_prop) 0 (by linarith)
    have e7 := c (fun h => z4 + h * τ - (z3 + h * P3)) (by fun_prop) 0 (by linarith)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with h a1 a2 a3 a4 a5 a6 a7
    refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hpos : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hh⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and hpos).exists
  have hd : 0 < h * (P4 - L4) := mul_pos hh (by linarith)
  refine ⟨h, z4 + h * τ, hh, a1, a2, a3, a4, ?_, ?_, a5, a6, a7⟩
  · rw [hτ]; nlinarith
  · rw [hτ]; nlinarith

/-- The quad identity gives `z4 < z3` (`z0 < 0`, `z4 < z5`, `0 < z4`, `t > 0`, `s + t > 1`; `s > 0` not needed). -/
theorem z4_lt_z3 {z0 z3 z4 z5 s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hz0 : z0 < 0) (hz4 : 0 < z4) (hz5 : z4 < z5)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0)) : z4 < z3 := by
  rw [hz3]
  nlinarith [mul_pos ht (sub_pos.2 hz5), mul_pos (sub_pos.2 hst) hz4,
    mul_pos (sub_pos.2 hst) (neg_pos.2 hz0)]

/-- Case `z4 ≤ B`: the three cuts and `c3'` give a positive spin (no `P0`, no quad identity). -/
theorem cuts' {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 : ℝ}
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5) (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6))
    (c3' : (m6 - P3) * (B - z4) < (z3 - B) * (P4 - m6)) :
    ∃ h T : ℝ, 0 < h ∧ Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T := by
  set h0 := (B - z4) / (P4 - m6) with hh0
  have h0nn : 0 ≤ h0 := div_nonneg (by linarith) hPg.le
  have h0e : h0 * (P4 - m6) = B - z4 := by rw [hh0]; field_simp
  have k1 : B + h0 * m6 < E := by
    have : h0 * m6 < E - B := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hPg.le]
    linarith
  have k2 : B + h0 * m6 < z5 + h0 * m5 := by
    have e : h0 * (m6 - m5) * (P4 - m6) = (m6 - m5) * (B - z4) := by rw [← h0e]; ring
    have : h0 * (m6 - m5) < z5 - B := by
      by_contra hc; push Not at hc
      linarith [mul_le_mul_of_nonneg_right hc hPg.le]
    linarith
  have k3 : z4 + h0 * L4 ≤ B + h0 * m6 := by
    nlinarith [mul_nonneg h0nn (sub_pos.2 hL).le]
  have k4 : B + h0 * m6 < z3 + h0 * P3 := by
    have e : h0 * (m6 - P3) * (P4 - m6) = (m6 - P3) * (B - z4) := by rw [← h0e]; ring
    have : h0 * (m6 - P3) < z3 - B := by
      by_contra hc; push Not at hc
      linarith [mul_le_mul_of_nonneg_right hc hPg.le]
    linarith
  have hev : ∀ᶠ h : ℝ in nhds h0, B + h * m6 < E ∧ B + h * m6 < z5 + h * m5 ∧
      z4 + h * L4 < E ∧ z4 + h * L4 < z5 + h * m5 ∧ B + h * m6 < z3 + h * P3 ∧
      z4 + h * L4 < z3 + h * P3 := by
    have c : ∀ g : ℝ → ℝ, Continuous g → g h0 < 0 → ∀ᶠ h : ℝ in nhds h0, g h < 0 := by
      intro g hg hk
      exact (hg.continuousAt (x := h0)).eventually (gt_mem_nhds hk)
    have e1 := c (fun h => B + h * m6 - E) (by fun_prop) (by linarith)
    have e2 := c (fun h => B + h * m6 - (z5 + h * m5)) (by fun_prop) (by linarith)
    have e3 := c (fun h => z4 + h * L4 - E) (by fun_prop) (by linarith)
    have e4 := c (fun h => z4 + h * L4 - (z5 + h * m5)) (by fun_prop) (by linarith)
    have e5 := c (fun h => B + h * m6 - (z3 + h * P3)) (by fun_prop) (by linarith)
    have e6 := c (fun h => z4 + h * L4 - (z3 + h * P3)) (by fun_prop) (by linarith)
    filter_upwards [e1, e2, e3, e4, e5, e6] with h a1 a2 a3 a4 a5 a6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hgt : ∀ᶠ h : ℝ in nhdsWithin h0 (Set.Ioi h0), h0 < h := self_mem_nhdsWithin
  obtain ⟨h, ⟨a1, a2, a3, a4, a5, a6⟩, hh⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hgt).exists
  have hpos : 0 < h := lt_of_le_of_lt h0nn hh
  have hl1u2 : B + h * m6 < z4 + h * P4 := by
    nlinarith [mul_lt_mul_of_pos_right hh hPg]
  have hl2u2 : z4 + h * L4 < z4 + h * P4 := by nlinarith [mul_pos hpos (sub_pos.2 hL)]
  have hlow : max (B + h * m6) (z4 + h * L4) <
      min E (min (z4 + h * P4) (min (z5 + h * m5) (z3 + h * P3))) :=
    max_lt (lt_min a1 (lt_min hl1u2 (lt_min a2 a5))) (lt_min a3 (lt_min hl2u2 (lt_min a4 a6)))
  obtain ⟨T, hT1, hT2⟩ := exists_between hlow
  obtain ⟨b1, b2⟩ := max_lt_iff.1 hT1
  obtain ⟨u1, u234⟩ := lt_min_iff.1 hT2
  obtain ⟨u2, u34⟩ := lt_min_iff.1 u234
  obtain ⟨u3, u4⟩ := lt_min_iff.1 u34
  have hT0 : 0 < T := by linarith [mul_pos hpos hm6]
  refine ⟨h, T, hpos, hT0, u1, b1, ?_, b2, u2, ?_, ?_, u4⟩
  · linarith [mul_le_mul_of_nonneg_left hL6 hpos.le]
  · linarith [mul_le_mul_of_nonneg_left hm5P hpos.le]
  · linarith [mul_le_mul_of_nonneg_left hm5U hpos.le]

/-- Satisfiability: `class11'` (with `P0 > 0` allowed: `P0` does not occur). -/
example : ∃ h T : ℝ, 0 < h ∧ Rows6 3 1 (3/2) 2 (9/2) 1 0 0 1 1 1 3 h T :=
  class11' (E := 3) (B := 1) (z4 := 3/2) (z5 := 2) (z3 := 9/2) (m6 := 1) (L6 := 0) (L4 := 0)
    (P4 := 1) (P5 := 1) (U5 := 1) (P3 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Satisfiability: `cuts'` (here `z4 = 1/2`, `P3 = 4`: `c3'` reads `-3 * 1/2 < 7/2 * 1`). -/
example : ∃ h T : ℝ, 0 < h ∧ Rows6 3 1 (1/2) 3 (9/2) 1 0 0 2 1 1 4 h T :=
  cuts' (E := 3) (B := 1) (z4 := 1/2) (z5 := 3) (z3 := 9/2) (m6 := 1) (m5 := 0) (L6 := 0) (L4 := 0)
    (P4 := 2) (P5 := 1) (U5 := 1) (P3 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A case where `P0 > 0` is allowed: `class11'` with `z0 = -1`, `P0 = 5` and `z3 = z4 + (-z0)`... only
`z4 < z3` matters. -/
example : ∃ h T : ℝ, 0 < h ∧ Rows6 3 1 (3/2) 2 (2) 1 0 0 1 1 1 (-7) h T :=
  class11' (E := 3) (B := 1) (z4 := 3/2) (z5 := 2) (z3 := 2) (m6 := 1) (L6 := 0) (L4 := 0)
    (P4 := 1) (P5 := 1) (U5 := 1) (P3 := -7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## `A0 + C0 > 0` universally -/

/-- `e * m + u > f`, i.e. `J > Z`, from `T.lt046` at `v = 5` (A608 item 1). -/
theorem J_gt_Z {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (inp x).Z < (inp x).J := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hb : 0 < (inp x).b := TT.X2_pos (v := 4) (by decide)
  have hlt := TT.lt046 (v := 5) (by decide)
  have hb' : oblX2 x 4 ≠ 0 := hb.ne'
  have h2 : omega4 x * oblX2 x 5 * oblX2 x 4 = (oblX0 x 4 + oblX6 x 4 - 1) * oblX2 x 5 := by
    simp only [omega4]; field_simp
  have h3 : 0 < oblX2 x 4 * (1 - (oblX0 x 5 + oblX6 x 5 - omega4 x * oblX2 x 5)) :=
    mul_pos hb (by linarith)
  simp only [In.Z, In.J, In.D, In.u, inp]
  nlinarith [h2, h3]

theorem ac_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hd1 : oblX0 x 5 < 1)
    (hV : 0 < (inp x).V) (hK : 0 < (inp x).K46) : 0 < (inp x).A0 + (inp x).C0 := by
  have hJ : 0 < (inp x).J := PinchS2.j_pos F
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  have hZJ := sub_pos.2 (J_gt_Z F)
  have key : (inp x).A0 + (inp x).C0 =
      ((inp x).J - (inp x).Z) / ((inp x).V * (inp x).K46) := by
    simp only [In.A0, In.C0, In.v, In.l]
    have hV' : (inp x).V ≠ 0 := hV.ne'
    have hK' : (inp x).K46 ≠ 0 := hK.ne'
    have hJ' : (inp x).J ≠ 0 := hJ.ne'
    have hu' : (inp x).u ≠ 0 := hu.ne'
    field_simp
    simp only [In.J, In.Z, In.K46, In.V, In.D, In.u]
    ring
  rw [key]; positivity


/-! ## Bridge-level corollaries (no `Z`, no `P0`) -/

theorem spinRows0_of_class11' {x : Fin 7 → ℝ³} {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4) (hz3 : z4 < z3) :
    ∃ μ T : ℝ, SpinRows0 x μ T := by
  obtain ⟨h, T, hh, hR⟩ := class11' hB hBz hzE hz5 hL hz3
  exact hbr h T hh hR

theorem spinRows0_of_cuts' {x : Fin 7 → ℝ³} {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5) (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6))
    (c3' : (m6 - P3) * (B - z4) < (z3 - B) * (P4 - m6)) :
    ∃ μ T : ℝ, SpinRows0 x μ T := by
  obtain ⟨h, T, hh, hR⟩ := cuts' hB hm6 hL6 hL hm5P hm5U hz4 hPg c2 c3 c3'
  exact hbr h T hh hR

/-! ## Hard-core corollaries, original orientation -/

theorem pinch_hard_core_of_11z' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨hz0, hz3, -, -, -, hPL⟩ := a14_facts_gen F hO hx3 hd1 hV' hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos (ac_pos F hd1 hV' hK) hW4]
  exact PinchS2.pinch_hard_core hCR hV ha hrc
    (spinRows0_of_class11' (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK) hB hBz hzE hz5 hL
      (z4_lt_z3 ht (by linarith) hz0 (hB.trans hBz) hz5 hz3))

theorem pinch_hard_core_of_cuts_z' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B) (hW4 : 0 < (inp x).W4)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3' : ((inp x).m6 - (inp x).P3) * ((inp x).B - (inp x).z4) <
      ((inp x).z3 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨-, -, -, hm6, hL6, hPL⟩ := a14_facts_gen F hO hx3 hd1 hV' hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos (ac_pos F hd1 hV' hK) hW4]
  exact PinchS2.pinch_hard_core hCR hV ha hrc
    (spinRows0_of_cuts' (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK) hB hm6 hL6 hL
      (min_le_left _ _) (min_le_right _ _) hz4 hPg c2 c3 c3')

/-! ## Mirror orientation -/

theorem pinch_hard_core_mir_of_11z' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4)
    (hK : 0 < (inp (mirr x)).K46) (hB : 0 < (inp (mirr x)).B)
    (hBz : (inp (mirr x)).B < (inp (mirr x)).z4) (hzE : (inp (mirr x)).z4 < (inp (mirr x)).E)
    (hz5 : (inp (mirr x)).z4 < (inp (mirr x)).z5) (hW4 : 0 < (inp (mirr x)).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (mirr x)).V := hV
  obtain ⟨hz0, hz3, -, -, -, hPL⟩ := a14_facts_gen G (SpinBridgeA14.ob1_mir hO) hx3' hd1 hV' hK
  have hL : (inp (mirr x)).L4 < (inp (mirr x)).P4 := by
    nlinarith [mul_pos (ac_pos G hd1 hV' hK) hW4]
  exact PinchS2.pinch_hard_core_mir hCR G hV ha hrc
    (spinRows0_of_class11' (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK) hB hBz hzE hz5 hL
      (z4_lt_z3 hs (by linarith) hz0 (hB.trans hBz) hz5 hz3))

theorem pinch_hard_core_mir_of_cuts_z' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4)
    (hK : 0 < (inp (mirr x)).K46) (hB : 0 < (inp (mirr x)).B) (hW4 : 0 < (inp (mirr x)).W4)
    (hz4 : (inp (mirr x)).z4 ≤ (inp (mirr x)).B) (hPg : 0 < (inp (mirr x)).P4 - (inp (mirr x)).m6)
    (c2 : (inp (mirr x)).m6 * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).E - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3 : ((inp (mirr x)).m6 - min (inp (mirr x)).P5 (inp (mirr x)).U5) *
        ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z5 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3' : ((inp (mirr x)).m6 - (inp (mirr x)).P3) * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z3 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (mirr x)).V := hV
  obtain ⟨-, -, -, hm6, hL6, hPL⟩ := a14_facts_gen G (SpinBridgeA14.ob1_mir hO) hx3' hd1 hV' hK
  have hL : (inp (mirr x)).L4 < (inp (mirr x)).P4 := by
    nlinarith [mul_pos (ac_pos G hd1 hV' hK) hW4]
  exact PinchS2.pinch_hard_core_mir hCR G hV ha hrc
    (spinRows0_of_cuts' (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK) hB hm6 hL6 hL
      (min_le_left _ _) (min_le_right _ _) hz4 hPg c2 c3 c3')

/-! ## Cell-1 level: `K46`, `B` discharged -/

theorem pinch_hard_core_of_11''' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact pinch_hard_core_of_11z' hCR hV ha hrc (K_of_uf hCR hu huf) hB hBz hzE hz5 hW4

theorem pinch_hard_core_of_cuts''' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4) (hq : oblX2 x 3 ≤ 1)
    (hW4 : 0 < (inp x).W4)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3' : ((inp x).m6 - (inp x).P3) * ((inp x).B - (inp x).z4) <
      ((inp x).z3 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hu : 0 < (inp x).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir1 hCR hq
  obtain ⟨huf, hB⟩ := B_u_of_data F hCR.1 hu mu hmu hden hm hh
  exact pinch_hard_core_of_cuts_z' hCR hV ha hrc (K_of_uf hCR hu huf) hB hW4 hz4 hPg c2 c3 c3'

theorem pinch_hard_core_mir_of_11''' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hr : oblX6 x 3 ≤ 1)
    (hBz : (inp (mirr x)).B < (inp (mirr x)).z4) (hzE : (inp (mirr x)).z4 < (inp (mirr x)).E)
    (hz5 : (inp (mirr x)).z4 < (inp (mirr x)).z5) (hW4 : 0 < (inp (mirr x)).W4) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  exact pinch_hard_core_mir_of_11z' hCR G hV ha hrc (K_of_uf hCRy hu huf) hB hBz hzE hz5 hW4

theorem pinch_hard_core_mir_of_cuts''' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (mirr x))
    (hV : 0 < (1 - oblX0 (mirr x) 5) * oblX6 (mirr x) 4 - (1 - oblX0 (mirr x) 4) * oblX6 (mirr x) 5)
    (ha : oblX0 (mirr x) 4 ≤ 1) (hrc : oblX6 (mirr x) 3 < oblX6 (mirr x) 4) (hr : oblX6 x 3 ≤ 1)
    (hW4 : 0 < (inp (mirr x)).W4)
    (hz4 : (inp (mirr x)).z4 ≤ (inp (mirr x)).B) (hPg : 0 < (inp (mirr x)).P4 - (inp (mirr x)).m6)
    (c2 : (inp (mirr x)).m6 * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).E - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3 : ((inp (mirr x)).m6 - min (inp (mirr x)).P5 (inp (mirr x)).U5) *
        ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z5 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6))
    (c3' : ((inp (mirr x)).m6 - (inp (mirr x)).P3) * ((inp (mirr x)).B - (inp (mirr x)).z4) <
      ((inp (mirr x)).z3 - (inp (mirr x)).B) * ((inp (mirr x)).P4 - (inp (mirr x)).m6)) : False := by
  have hCRy := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have hu : 0 < (inp (mirr x)).u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨mu, hmu, hden, hm, hh⟩ := mir2 hCR hr
  obtain ⟨huf, hB⟩ := B_u_of_data (sym24 F) hCRy.1 hu mu hmu hden hm hh
  exact pinch_hard_core_mir_of_cuts_z' hCR G hV ha hrc (K_of_uf hCRy hu huf) hB hW4 hz4 hPg c2 c3 c3'

end Minimality.SpinCuts2
