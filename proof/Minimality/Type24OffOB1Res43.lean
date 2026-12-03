module

public import Minimality.Type24OffOB1Res42

/-!
# Type24OffOB1Res43

J0 regime IV closed (both chords) and the open statement All43.  t be > 1 from not FacetCellF (j0iv_hbt: identity (t - 1) nC2 = s (t be - 1) + nC6 and the facet-3 cell j0iv_cell3: nC2 > 0 and nC6 > 0 give FacetCellF); likewise nC6 <= 0 (j0iv_n6).  j0disp_IV2: the one-cell dispatch with not FacetCellF in place of hlam; the tie stratum nC6 = 0 of the D35p branch by the letter a133_D35p_w0 (view x3 - x5, third level x4 - x0).  j0IV_close2 has no residue.  OpenSpecialAll43: only K0RestRA7 (K0 regimes G1, R4) remains off OB1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

local macro "ipz " I:term : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I])

local macro "ipzat " I:term " at " h:ident : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I] at $h:ident)

theorem j0iv_nC_id (x : Fin 7 → ℝ³) (s t : ℝ) :
    (t - 1) * a131nC2 x s = s * (t * vmBe x - 1) + a131nC6 x s t := by
  unfold a131nC2 a131nC6; ring

theorem j0iv_eps (P2 P6 c2 c6 : ℝ) (h2 : 0 < c2) (h6 : 0 < c6) :
    ∃ e : ℝ, 0 < e ∧ e * P2 < c2 ∧ e * P6 < c6 := by
  refine ⟨min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))), ?_, ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · have h1 : min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) ≤ c2 / (2 * (|P2| + 1)) := min_le_left _ _
    have hp : 0 < 2 * (|P2| + 1) := by positivity
    have h3 : c2 / (2 * (|P2| + 1)) * P2 ≤ c2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
      nlinarith [le_abs_self P2, abs_nonneg P2]
    have h4 : min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) * P2 ≤ c2 / (2 * (|P2| + 1)) * |P2| := by
      calc _ ≤ min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) * |P2| :=
            mul_le_mul_of_nonneg_left (le_abs_self P2) (le_min (by positivity) (by positivity))
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h5 : c2 / (2 * (|P2| + 1)) * |P2| ≤ c2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
      nlinarith [abs_nonneg P2]
    linarith
  · have h1 : min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) ≤ c6 / (2 * (|P6| + 1)) := min_le_right _ _
    have hp : 0 < 2 * (|P6| + 1) := by positivity
    have h4 : min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) * P6 ≤ c6 / (2 * (|P6| + 1)) * |P6| := by
      calc _ ≤ min (c2 / (2 * (|P2| + 1))) (c6 / (2 * (|P6| + 1))) * |P6| :=
            mul_le_mul_of_nonneg_left (le_abs_self P6) (le_min (by positivity) (by positivity))
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h5 : c6 / (2 * (|P6| + 1)) * |P6| ≤ c6 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
      nlinarith [abs_nonneg P6]
    linarith

theorem j0iv_cell3 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (h2 : 0 < a131nC2 x s) (h6 : 0 < a131nC6 x s t) : Z0.FacetCellF F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  -- facet 2
  have a2 : 0 < -F.f 2 (x 4) := neg_pos.2 (F.neg 2 4 (by decide))
  have e2 : F.f 2 (x 2) - F.f 2 (x 4) = vmAl x * (F.f 2 (x 0) - F.f 2 (x 4)) +
      vmBe x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) :=
    vm_expand F hc hRA.2.2 hd 2 2
  have r2 := j0la_R5 F hd 2
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at r2
  have k2 : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
    unfold a131nC2
    linear_combination (-1 : ℝ) * e2 + (-(vmBe x)) * r2
  have c2 : 0 < F.f 2 (x 6) - F.f 2 (x 4) := by
    have : 0 < vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) := by rw [k2]; exact mul_pos a2 h2
    exact (mul_pos_iff_of_pos_left hga).1 this
  -- facet 6
  have n6 := j0la_n6 F hd
  have b6 : 0 < -F.f 6 (x 4) := neg_pos.2 (F.neg 6 4 (by decide))
  have e6 : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
      vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) :=
    vm_expand F hc hRA.2.2 hd 6 2
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e6
  have k6 : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = (-F.f 6 (x 4)) * a131nC6 x s t := by
    unfold a131nC6
    linear_combination (-(s + t - 1)) * e6 + (-(vmAl x)) * n6
  have c6 : 0 < F.f 6 (x 6) - F.f 6 (x 4) := by
    have : 0 < (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) := by rw [k6]; exact mul_pos b6 h6
    exact (mul_pos_iff_of_pos_left (mul_pos hm hga)).1 this
  obtain ⟨e, he, hl2, hl6⟩ := j0iv_eps ((2 - s) * (-F.f 2 (x 4)))
    ((F.f 6 (x 0) - F.f 6 (x 4)) + (-F.f 6 (x 4))) _ _ c2 c6
  refine ⟨3, e • (x 0 - x 4) + e • (x 3 - x 4) - (x 6 - x 4), ?_, ?_⟩
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub]
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    linarith [F.neg 3 6 (by decide)]
  · intro k hk
    simp only [Z0.nb] at hk
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub]
    fin_cases hk
    · -- 4
      rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
      nlinarith [mul_pos he (neg_pos.2 (F.neg 4 3 (by decide)))]
    · -- 8
      rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
      nlinarith [mul_pos he (neg_pos.2 (F.neg 8 0 (by decide)))]
    · -- 6
      rw [F.zero 6 3 (by decide)]
      nlinarith
    · -- 2
      rw [F.zero 2 0 (by decide)]
      nlinarith

theorem j0iv_hbt (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hst : 1 < s + t) (ht1 : 1 < t) (hD : vmAl x < (s + t - 1) * vmBe x) (hC : ¬ Z0.FacetCellF F) :
    1 < t * vmBe x := by
  by_contra h
  push Not at h
  have hm : 0 < s + t - 1 := by linarith
  have h2 : 0 < a131nC2 x s := by unfold a131nC2; nlinarith
  have h6 : 0 < a131nC6 x s t := by
    unfold a131nC6
    nlinarith [mul_nonneg hm.le (sub_nonneg.2 h), mul_pos (sub_pos.2 ht1) (sub_pos.2 hD)]
  exact hC (j0iv_cell3 F hRA hd hm h2 h6)

theorem j0iv_n6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hst : 1 < s + t) (ht1 : 1 < t) (hD : vmAl x < (s + t - 1) * vmBe x) (hC : ¬ Z0.FacetCellF F) :
    a131nC6 x s t ≤ 0 := by
  by_contra h
  push Not at h
  have hm : 0 < s + t - 1 := by linarith
  have hb := j0iv_hbt F hRA hd hst ht1 hD hC
  have hid := j0iv_nC_id x s t
  have h2 : 0 < a131nC2 x s := by
    have : 0 < (t - 1) * a131nC2 x s := by
      rw [hid]; nlinarith [mul_pos hs (sub_pos.2 hb)]
    exact (mul_pos_iff_of_pos_left (sub_pos.2 ht1)).1 this
  exact hC (j0iv_cell3 F hRA hd hm h2 h)

theorem j0iv_D05_hyps (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hD : vmAl x < (s + t - 1) * vmBe x) (hbt : 1 < t * vmBe x) (hs1 : s < 1)
    (hfail : vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))) :
    a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧ vmBe x * vmB x < (1 - s) * vmAl x * vmA x := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have h1s : 0 < 1 - s := by linarith
  have hlam : s + t - 1 ≤ vmAl x * t := by
    have h1 : 0 < vmB x * (t * vmBe x - 1) := mul_pos hB (by linarith)
    have h2 : 0 < (1 - s) * vmA x := mul_pos h1s hA
    have h3 : 0 < t * vmAl x - (s + t - 1) := by
      by_contra h3; push Not at h3
      nlinarith [mul_nonneg h2.le (neg_nonneg.2 h3)]
    linarith
  exact j0disp_D05_hyps_IV_gen F hRA hd hs ht0 hst hD hlam hs1 hfail

/-! ### The tie letter D35p_w0 -/

def d35L0 : Fin 3 → Lev := ![Lev.pair 3 5, Lev.pair 6 4, Lev.pair 4 0]

theorem d35_lt0 (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, x 3 - x 5⟫ - ⟪x v - x 4, x 3 - x 5⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫)
        (⟪x w - x 4, x 4 - x 0⟫ - ⟪x v - x 4, x 4 - x 0⟫) :=
  j0la_lexLt F d35L0 _ v w

theorem d35_lex0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (I : JIp x s t) (hB : 0 < vmB x)
    (hC : 0 < vmC x) (ht1 : 1 < t)
    (hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x) :
    LexLt3 (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 3) ∧
    LexLt3 (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
  have ht0 : 0 < t := by linarith
  have T4 : ⟪x 4 - x 4, x 3 - x 5⟫ = 0 := by simp
  have T6 : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by
    have := j0lc_t35 hd (x 6 - x 4)
    ipzat I at this
    have h0 : t * ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by rw [this]; ring
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h ht0.ne'
    · exact h
  have T3 : 0 < ⟪x 3 - x 4, x 3 - x 5⟫ := by
    have := j0lc_t35 hd (x 3 - x 4)
    ipzat I at this
    refine (mul_pos_iff_of_pos_left ht0).1 ?_
    rw [this]; nlinarith [mul_pos (sub_pos.2 ht1) hB]
  have T2 : 0 < ⟪x 2 - x 4, x 3 - x 5⟫ := by
    have := j0lc_t35 hd (x 2 - x 4)
    ipzat I at this
    refine (mul_pos_iff_of_pos_left ht0).1 ?_
    rw [this]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [d35_lt0]; ipz I
    rw [T4, T6]
    right; refine ⟨by ring, Or.inl (by linarith)⟩
  · rw [d35_lt0]; ipz I
    rw [T4]
    left; linarith
  · rw [d35_lt0]; ipz I
    rw [T6]
    left; linarith

theorem a133_D35p_w0 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (ht1 : 1 < t) (hn6 : a131nC6 x s t ≤ 0)
    (hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l46, l43, l62⟩ := d35_lex0 F hd I hB hC ht1 hz
  have L : ∀ k : Fin 9, ⟪F.N k, x 3 - x 5⟫ =
      -(s + t - 1) * F.f k (x 0) + s * F.f k (x 4) + (t - 1) * F.f k (x 5) := by
    intro k
    rw [F.inner_sub]
    have e := j0la_R5 F hd k
    linear_combination e
  have g0 : ⟪F.N 0, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 0 0 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 0 4 (by decide))), mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 0 5 (by decide)))]
  have g1 : ⟪F.N 1, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 1 0 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 1 4 (by decide))), mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 1 5 (by decide)))]
  have g2 : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 2 4 (by decide)))]
  have g4 : ⟪F.N 4, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 4 5 (by decide)))]
  have g5 : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    rw [L, j0la_f5v F 0, j0la_f5v F 4, j0la_f5v F 5]
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have a0 : oblX0 x 0 = 1 := by
      have hD : det24 x ≠ 0 := by intro h; norm_num [oblX0, h] at h4
      simp only [oblX0]; exact div_self hD
    rw [a0]
    have hb : 0 < s * (oblX0 x 4 - 1) + (t - 1) * (oblX0 x 5 - 1) := by
      rcases hcor with h | h
      · nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg (sub_pos.2 ht1).le (sub_nonneg.2 h5)]
      · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h4), mul_pos (sub_pos.2 ht1) (sub_pos.2 h)]
    nlinarith [mul_pos hb (neg_pos.2 g)]
  have g30 : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have g31 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have g60 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have g70 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  have g80 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  rcases hn6.lt_or_eq with hn | hn
  · have g61 := j0lc_f6c F hc hRA' hd hm hn
    exact lexAny_of_view F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) d35Rim
      ({7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9))
      [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (3, 0, SignType.zero),
        (3, 1, SignType.neg), (4, 0, SignType.neg), (5, 0, SignType.neg), (6, 0, SignType.zero),
        (6, 1, SignType.neg), (7, 0, SignType.pos), (8, 0, SignType.pos)]
      ⟨g0, g1, g2, g30, g31, g4, g5, g60, g61, g70, g80⟩ [] trivial [] trivial
      [[(4, 6)], [(4, 3)], [(6, 2)]] ⟨l46, l43, l62⟩ (by decide)
  · have hga := j0lc_ga_pos F hc hRA' hd
    have e : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
        vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) :=
      vm_expand F hc hRA' hd 6 2
    have n6 := j0la_n6 F hd
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
    have b6 : 0 < -F.f 6 (x 4) := neg_pos.2 (F.neg 6 4 (by decide))
    have key : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = (-F.f 6 (x 4)) * a131nC6 x s t := by
      unfold a131nC6
      linear_combination (-(s + t - 1)) * e + (-(vmAl x)) * n6
    have g61 : ⟪F.N 6, x 6 - x 4⟫ = 0 := by
      rw [F.inner_sub]
      have h0 : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = 0 := by rw [key, hn]; ring
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (mul_pos hm hga).ne'
      · exact h
    have g62 : ⟪F.N 6, x 4 - x 0⟫ < 0 := by
      rw [F.inner_sub]
      have : 0 < (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) := by
        rw [n6]; exact mul_pos (sub_pos.2 ht1) b6
      have := (mul_pos_iff_of_pos_left hm).1 this
      linarith
    exact lexAny_of_view F d35L0 (![0, 0, 0] : Fin 3 → ℝ³) d35Rim
      ({7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9))
      [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (3, 0, SignType.zero),
        (3, 1, SignType.neg), (4, 0, SignType.neg), (5, 0, SignType.neg), (6, 0, SignType.zero),
        (6, 1, SignType.zero), (6, 2, SignType.neg), (7, 0, SignType.pos), (8, 0, SignType.pos)]
      ⟨g0, g1, g2, g30, g31, g4, g5, g60, g61, g62, g70, g80⟩ [] trivial [] trivial
      [[(4, 6)], [(4, 3)], [(6, 2)]] ⟨l46, l43, l62⟩ (by decide)

theorem j0disp_IV2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hC : ¬ Z0.FacetCellF F) (hR : J0AsmRestIV F s t)
    (hnotie : (s + t - 1) * vmAl x * vmA x ≠ (t - 1) * vmBe x * vmB x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hal0 := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have ht1 : 1 < t := hR.1
  have hbg : 1 ≤ vmBe x + vmGa x := hR.2.1.le
  have hm : 0 < s + t - 1 := by linarith
  have tbe := j0iv_hbt F hRA hd hst ht1 hD hC
  by_cases hf : s < 1 ∧ vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))
  · obtain ⟨hn2, hn7, hz⟩ := j0iv_D05_hyps F hRA hd hs ht0 hst hD tbe hf.1 hf.2
    exact a131_D05 F hRA hd hs ht0 hst h4 h5 hf.1 hn2 hn7 hz
  · have hP2 : s < 1 → (1 - s) * vmA x * (t * vmAl x - (s + t - 1)) < vmB x * (t * vmBe x - 1) :=
      fun h => not_le.1 (fun h' => hf ⟨h, h'⟩)
    by_cases hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x
    · exact a133_D35p_w0 F hRA hd hs ht0 h4 h5 hcor ht1 (j0iv_n6 F hRA hd hs hst ht1 hD hC) hz
    · have hz' : (t - 1) * vmBe x * vmB x < (s + t - 1) * vmAl x * vmA x :=
        lt_of_le_of_ne (not_lt.1 hz) (fun h => hnotie h.symm)
      have hP6 : (t - 1) * vmB x * vmBe x < (s + t - 1) * vmA x * vmAl x := by nlinarith
      obtain ⟨w, hw, h2, hf6, hp, hq⟩ := j0w_exists hA hB hal0 hbe hs hm tbe hD hP2 hP6
      exact j0disp_cell F hRA hd hs ht0 hst h4 h5 hcor hw h2 hf6 hbg hp hq

theorem j0IV_close2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hC : ¬ Z0.FacetCellF F)
    (hnH : min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫)
    (hR : J0AsmRestIV F s t) : Gen.LexAny F :=
  j0disp_IV2 F hRA hd hs ht0 hst h4 h5 hcor hD hC hR (j0pIV_noTie F hRA hd ht0 hst hD hnH)

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def Q45ResSTG43 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA7 F s t

def Q45ResWG43 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG43 F s t

theorem j0resB_close43 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0bF F s) (r : J0ResB41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F r.1 hd h4 h5 b2
  have hK : kOm x < 0 := p.1.1.1.1.1
  have hK' : 0 < kOm (x ∘ Sym.pi24) := by rw [sp2_kOm_pi24]; linarith
  have hC : ¬ Z0.FacetCellF F := (holeFull_of_hole24 h).1.2.1
  have hnH : min ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 5⟫
        ⟪(x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 5⟫ <
      max ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 5⟫
        ⟪(x ∘ Sym.pi24) 5, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 5⟫ := by
    have := p.1.1.1.1.2.2.1
    simp only [Function.comp_apply]
    rw [max_comm]
    exact this
  exact Sym.lexAny_sym F (j0IV_close2 (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4
    (hcor_of_nw (comb_noWall_sym hNW) m3 m4) (j0w_delta_neg (Sym.sym24 F) m1 m2 hs hK')
    (fun h' => hC (j64g_fc_sym F h')) hnH r.2.1)

theorem j0resD_close43 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0dF F t) (r : J0ResD41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  exact j0IV_close2 F r.1 hd hs ht hst h4 h5 (hcor_of_nw hNW h4 h5)
    (j0w_delta_neg F r.1 hd ht p.1.1.1.1.1) (holeFull_of_hole24 h).1.2.1 p.1.1.1.1.2.2.1 r.2.1

theorem q45ResSTG43_of_42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (q : Q45ResSTG42 F s t) : Q45ResSTG43 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases q with ⟨p, r⟩ | q | ⟨p, r⟩
  · exact (hL (j0resB_close43 h hO hNW hd hs ht hst p r)).elim
  · exact q
  · exact (hL (j0resD_close43 h hO hNW hd hs ht hst p r)).elim

theorem resW_dispatch_all43 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG43 F := by
  rcases resW_dispatch_all42 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG43_of_42 h hO (noWall_of_all28 hR) hs ht hst hd hp⟩

/-- **Open statement All43:** `OpenSpecialAll42` with the J0b / J0d regime IV pieces closed (`j0IV_close2`,
chord 64 and its mirror).  Only `K0RestRA7` is left. -/
def OpenSpecialAll43 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG43 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All43 (h1 : OpenOB1) (h2 : OpenSpecialAll43) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all43 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
