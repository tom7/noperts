module

public import Minimality.PinchS2

@[expose] public section

/-!
# SpinCuts: scalar reduction of the spin row LP (Astra A14), step 1.
-/

set_option autoImplicit false

namespace Minimality.SpinCuts

/-- The nine reduced rows (6) of A14 in `(T,h)`. -/
def Rows6 (E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T : ℝ) : Prop :=
  0 < T ∧ T < E ∧ B + h * m6 < T ∧ B + h * L6 < T ∧ z4 + h * L4 < T ∧ T < z4 + h * P4 ∧
    T < z5 + h * P5 ∧ T < z5 + h * U5 ∧ T < z3 + h * P3

/-- Both rows at 3 follow from the rows at 4, 5, `T > 0` (quad identity, `z0 < 0`, `P0 < 0`). -/
theorem row3 {z0 z3 z4 z5 P0 P3 P4 P5 s t h T : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hz0 : z0 < 0) (hP0 : P0 < 0) (hh : 0 < h)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0))
    (hT : 0 < T) (h4 : T < z4 + h * P4) (h5 : T < z5 + h * P5) : T < z3 + h * P3 := by
  have h1 : 0 < s * (z4 + h * P4 - T) := mul_pos hs (by linarith)
  have h2 : 0 < t * (z5 + h * P5 - T) := mul_pos ht (by linarith)
  have h3 : 0 < (s + t - 1) * (T + (-z0) + h * (-P0)) :=
    mul_pos (by linarith) (by nlinarith)
  rw [hz3, hP3]; nlinarith

/-- Class (11): `B < z4 < min(E, z5)` and `L46_4 < P4` (i.e. `W4 > 0`): small positive spin works. -/
theorem class11 {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0)) :
    ∃ h T : ℝ, 0 < h ∧ Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T := by
  set τ := (L4 + P4) / 2 with hτ
  have hev : ∀ᶠ h : ℝ in nhds 0, 0 < z4 + h * τ ∧ z4 + h * τ < E ∧ B + h * m6 < z4 + h * τ ∧
      B + h * L6 < z4 + h * τ ∧ z4 + h * τ < z5 + h * P5 ∧ z4 + h * τ < z5 + h * U5 := by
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
    filter_upwards [e1, e2, e3, e4, e5, e6] with h a1 a2 a3 a4 a5 a6
    refine ⟨a1, a2, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hpos : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, ⟨a1, a2, a3, a4, a5, a6⟩, hh⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and hpos).exists
  refine ⟨h, z4 + h * τ, hh, a1, a2, a3, a4, ?_, ?_, a5, a6, ?_⟩
  · have : 0 < h * (P4 - L4) := mul_pos hh (by linarith)
    rw [hτ]; nlinarith
  · have : 0 < h * (P4 - L4) := mul_pos hh (by linarith)
    rw [hτ]; nlinarith
  · exact row3 hs ht hst hz0 hP0 hh hz3 hP3 a1 (by rw [hτ]; nlinarith [mul_pos hh (sub_pos.2 hL)]) a5

/-- Case `z4 ≤ B`: the three cuts give a positive spin. -/
theorem cuts {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4) (hQ : m5 < m6)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0))
    (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6)) :
    ∃ h T : ℝ, 0 < h ∧ Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T := by
  set h0 := (B - z4) / (P4 - m6) with hh0
  have h0nn : 0 ≤ h0 := div_nonneg (by linarith) hPg.le
  have h0e : h0 * (P4 - m6) = B - z4 := by rw [hh0]; field_simp
  -- values at h0
  have k1 : B + h0 * m6 < E := by
    have : h0 * m6 < E - B := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hPg.le]
    linarith
  have k2 : B + h0 * m6 < z5 + h0 * m5 := by
    have : h0 * (m6 - m5) < z5 - B := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hPg.le]
    linarith
  have k3 : z4 + h0 * L4 ≤ B + h0 * m6 := by
    nlinarith [mul_nonneg h0nn (sub_pos.2 hL).le]
  have hev : ∀ᶠ h : ℝ in nhds h0, B + h * m6 < E ∧ B + h * m6 < z5 + h * m5 ∧
      z4 + h * L4 < E ∧ z4 + h * L4 < z5 + h * m5 := by
    have c : ∀ g : ℝ → ℝ, Continuous g → g h0 < 0 → ∀ᶠ h : ℝ in nhds h0, g h < 0 := by
      intro g hg hk
      exact (hg.continuousAt (x := h0)).eventually (gt_mem_nhds hk)
    have e1 := c (fun h => B + h * m6 - E) (by fun_prop) (by linarith)
    have e2 := c (fun h => B + h * m6 - (z5 + h * m5)) (by fun_prop) (by linarith)
    have e3 := c (fun h => z4 + h * L4 - E) (by fun_prop) (by linarith)
    have e4 := c (fun h => z4 + h * L4 - (z5 + h * m5)) (by fun_prop) (by linarith)
    filter_upwards [e1, e2, e3, e4] with h a1 a2 a3 a4

    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hgt : ∀ᶠ h : ℝ in nhdsWithin h0 (Set.Ioi h0), h0 < h := self_mem_nhdsWithin
  obtain ⟨h, ⟨a1, a2, a3, a4⟩, hh⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hgt).exists
  have hpos : 0 < h := lt_of_le_of_lt h0nn hh
  have hl1u2 : B + h * m6 < z4 + h * P4 := by
    nlinarith [mul_lt_mul_of_pos_right hh hPg]
  have hl2u2 : z4 + h * L4 < z4 + h * P4 := by nlinarith [mul_pos hpos (sub_pos.2 hL)]
  have hlow : max (B + h * m6) (z4 + h * L4) < min E (min (z4 + h * P4) (z5 + h * m5)) := by
    exact max_lt (lt_min a1 (lt_min hl1u2 a2)) (lt_min a3 (lt_min hl2u2 a4))
  obtain ⟨T, hT1, hT2⟩ := exists_between hlow
  obtain ⟨b1, b2⟩ := max_lt_iff.1 hT1
  obtain ⟨u1, u23⟩ := lt_min_iff.1 hT2
  obtain ⟨u2, u3⟩ := lt_min_iff.1 u23
  have hT0 : 0 < T := by linarith [mul_pos hpos hm6]
  refine ⟨h, T, hpos, hT0, u1, b1, ?_, b2, u2, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hL6 hpos.le]
  · linarith [mul_le_mul_of_nonneg_left hm5P hpos.le]
  · linarith [mul_le_mul_of_nonneg_left hm5U hpos.le]
  · exact row3 hs ht hst hz0 hP0 hpos hz3 hP3 hT0 u2 (by linarith [mul_le_mul_of_nonneg_left hm5P hpos.le])

/-- Converse certificate (rows 6>1, 4<3, 2>5 with multipliers `(m6, P4, Pgap)`, and 6>1, 4<3, 5 rows):
if the rows hold at some `h > 0` with `z4 ≤ B`, `0 < m6`, `0 < Qgap`, then the three cuts hold. -/
theorem cuts_of_rows {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T : ℝ}
    (hm6 : 0 < m6) (hz4 : z4 ≤ B) (hh : 0 < h) (hQ : min P5 U5 < m6)
    (hR : Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T) :
    0 < P4 - m6 ∧ m6 * (B - z4) < (E - B) * (P4 - m6) ∧
      (m6 - min P5 U5) * (B - z4) < (z5 - B) * (P4 - m6) := by
  obtain ⟨-, hTE, h6, -, -, h4, h5, h5', -⟩ := hR
  have hm5 : h * min P5 U5 ≤ h * P5 := mul_le_mul_of_nonneg_left (min_le_left _ _) hh.le
  have hm5' : h * min P5 U5 ≤ h * U5 := mul_le_mul_of_nonneg_left (min_le_right _ _) hh.le
  have hm5T : T < z5 + h * min P5 U5 := by
    rcases min_choice P5 U5 with e | e <;> rw [e] <;> linarith
  have g1 : B - z4 < h * (P4 - m6) := by nlinarith
  have g2 : h * m6 < E - B := by linarith
  have g3 : h * (m6 - min P5 U5) < z5 - B := by nlinarith
  have hPg : 0 < P4 - m6 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hh.le (sub_nonneg.2 hc)]
  have hQ' : 0 < m6 - min P5 U5 := by linarith
  refine ⟨hPg, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left g1 hm6, mul_lt_mul_of_pos_right g2 hPg]
  · nlinarith [mul_lt_mul_of_pos_left g1 hQ', mul_lt_mul_of_pos_right g3 hPg]

/-! ## Satisfiability examples (hypotheses of `class11` and `cuts` hold at explicit points) -/

example : ∃ h T : ℝ, 0 < h ∧ Rows6 3 1 (3/2) 2 (9/2) 1 0 0 1 1 1 3 h T :=
  class11 (E := 3) (B := 1) (z4 := 3/2) (z5 := 2) (z3 := 9/2) (m6 := 1) (L6 := 0) (L4 := 0)
    (P4 := 1) (P5 := 1) (U5 := 1) (P3 := 3) (z0 := -1) (P0 := -1) (s := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∃ h T : ℝ, 0 < h ∧ Rows6 3 1 (1/2) 3 (9/2) 1 0 0 2 1 1 4 h T :=
  cuts (E := 3) (B := 1) (z4 := 1/2) (z5 := 3) (z3 := 9/2) (m6 := 1) (m5 := 0) (L6 := 0) (L4 := 0)
    (P4 := 2) (P5 := 1) (U5 := 1) (P3 := 4) (z0 := -1) (P0 := -1) (s := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Step 2: bridge as a named Prop, and corollaries -/

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree
  Minimality.PinchS

/-- **The change of variables of A14 sec. 2** (named, NOT proved here): the nine scalar rows (6) at a
positive spin `h` and shift `T` (with the scalars the closed forms `E = z2`, `B = z6`, `z4`, `z5`, `m6`, ...
of A14) give the ten physical rows `SpinRows0 x μ T'` at `μ = -h Δ / δ`, `T' = T`. -/
def SpinBridge (x : Fin 7 → ℝ³) (E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 : ℝ) : Prop :=
  ∀ h T : ℝ, 0 < h → Rows6 E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 h T → ∃ μ T' : ℝ, SpinRows0 x μ T'

theorem spinRows0_of_class11 {x : Fin 7 → ℝ³} {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0)) :
    ∃ μ T : ℝ, SpinRows0 x μ T := by
  obtain ⟨h, T, hh, hR⟩ := class11 hB hBz hzE hz5 hL hs ht hst hz0 hP0 hz3 hP3
  exact hbr h T hh hR

theorem spinRows0_of_cuts {x : Fin 7 → ℝ³}
    {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4) (hQ : m5 < m6)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0))
    (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6)) :
    ∃ μ T : ℝ, SpinRows0 x μ T := by
  obtain ⟨h, T, hh, hR⟩ := cuts hB hm6 hL6 hL hQ hm5P hm5U hs ht hst hz0 hP0 hz3 hP3 hz4 hPg c2 c3
  exact hbr h T hh hR

/-- `pinch_hard_core` with the row LP replaced by class (11). -/
theorem pinch_hard_core_of_11 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s0 t0 : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s0 t0)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0)) : False :=
  PinchS2.pinch_hard_core hCR hV ha hrc
    (spinRows0_of_class11 hbr hB hBz hzE hz5 hL hs ht hst hz0 hP0 hz3 hP3)

/-- `pinch_hard_core` with the row LP replaced by the three cuts (case `z4 ≤ B`). -/
theorem pinch_hard_core_of_cuts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s0 t0 : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s0 t0)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge x E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4) (hQ : m5 < m6)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0))
    (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6)) : False :=
  PinchS2.pinch_hard_core hCR hV ha hrc
    (spinRows0_of_cuts hbr hB hm6 hL6 hL hQ hm5P hm5U hs ht hst hz0 hP0 hz3 hP3 hz4 hPg c2 c3)

/-- Mirror of `pinch_hard_core_of_11`: row LP of `x ∘ pi24` replaced by class (11) (scalars of `x ∘ pi24`). -/
theorem pinch_hard_core_mir_of_11 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s0 t0 : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s0 t0)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    {E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge (x ∘ Minimality.T24.Sym.pi24) E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hBz : B < z4) (hzE : z4 < E) (hz5 : z4 < z5) (hL : L4 < P4)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0)) : False :=
  PinchS2.pinch_hard_core_mir hCR G hV ha hrc
    (spinRows0_of_class11 hbr hB hBz hzE hz5 hL hs ht hst hz0 hP0 hz3 hP3)

/-- Mirror of `pinch_hard_core_of_cuts`. -/
theorem pinch_hard_core_mir_of_cuts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s0 t0 : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s0 t0)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    {E B z4 z5 z3 m6 m5 L6 L4 P4 P5 U5 P3 z0 P0 s t : ℝ}
    (hbr : SpinBridge (x ∘ Minimality.T24.Sym.pi24) E B z4 z5 z3 m6 L6 L4 P4 P5 U5 P3)
    (hB : 0 < B) (hm6 : 0 < m6) (hL6 : L6 ≤ m6) (hL : L4 < P4) (hQ : m5 < m6)
    (hm5P : m5 ≤ P5) (hm5U : m5 ≤ U5)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hz0 : z0 < 0) (hP0 : P0 < 0)
    (hz3 : z3 = s * z4 + t * z5 + (s + t - 1) * (-z0))
    (hP3 : P3 = s * P4 + t * P5 + (s + t - 1) * (-P0))
    (hz4 : z4 ≤ B)
    (hPg : 0 < P4 - m6) (c2 : m6 * (B - z4) < (E - B) * (P4 - m6))
    (c3 : (m6 - m5) * (B - z4) < (z5 - B) * (P4 - m6)) : False :=
  PinchS2.pinch_hard_core_mir hCR G hV ha hrc
    (spinRows0_of_cuts hbr hB hm6 hL6 hL hQ hm5P hm5U hs ht hst hz0 hP0 hz3 hP3 hz4 hPg c2 c3)

end Minimality.SpinCuts
