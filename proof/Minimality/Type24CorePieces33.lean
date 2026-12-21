module

public import Minimality.Type24CorePieces32
public import Minimality.Type24OB1U3

/-!
# Type 24 Core Pieces 33 (Task HS)

Closes the weak-crown boundary `C164Crown06` (`max ≤ min`) for `Ob1u3PersistTie` (`(0, 6)`, `(5, 0)`,
`(3, 5)`) and `Ob1u3TriplePt`, and bridges to `hs_ob1UTieWR : OB1UTieWR`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Split Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}
/-! ## Shared `PersistTie` normal-parallel helpers -/

private lemma hs_cross_eq_zero_smul (a u v : ℝ³) (h : cross u v = 0) :
    ⟪a, u⟫ • v = ⟪a, v⟫ • u := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [cross] at h0 h1 h2
  ext i
  fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three]
  · linear_combination a.ofLp 2 * h1 - a.ofLp 1 * h2
  · linear_combination a.ofLp 0 * h2 - a.ofLp 2 * h0
  · linear_combination a.ofLp 1 * h0 - a.ofLp 0 * h1

private lemma hs_cross_cross_eq (a u v : ℝ³) :
    cross a (cross u v) = ⟪a, v⟫ • u - ⟪a, u⟫ • v := by
  ext i
  fin_cases i <;>
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;>
    ring

private lemma hs_cross_236_ne_zero (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := by
  intro h0
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have h80 : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
    rw [← F.hN 8 (x 3) (x 2), F.zero 8 3 (by decide), zero_sub, neg_pos]
    exact F.neg 8 2 (by decide)
  have h81 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [← F.hN 8 (x 6) (x 2), F.zero 8 6 (by decide), zero_sub, neg_pos]
    exact F.neg 8 2 (by decide)
  have hsm4 := hs_cross_eq_zero_smul (F.N 4) (x 3 - x 2) (x 6 - x 2) h0
  have hsm8 := hs_cross_eq_zero_smul (F.N 8) (x 3 - x 2) (x 6 - x 2) h0
  have h4_eq : ⟪F.N 4, x 3 - x 2⟫ • (x 6 - x 2) = ⟪F.N 4, x 6 - x 2⟫ • (x 3 - x 2) := by
    simpa [real_inner_comm] using hsm4
  have h8_eq : ⟪F.N 8, x 3 - x 2⟫ • (x 6 - x 2) = ⟪F.N 8, x 6 - x 2⟫ • (x 3 - x 2) := by
    simpa [real_inner_comm] using hsm8
  have h62_ne : x 6 - x 2 ≠ 0 := by
    intro heq
    rw [heq, inner_zero_right] at h41
    exact lt_irrefl 0 h41
  have hcoeff :
      (⟪F.N 4, x 3 - x 2⟫ * ⟪F.N 8, x 6 - x 2⟫ -
        ⟪F.N 8, x 3 - x 2⟫ * ⟪F.N 4, x 6 - x 2⟫) • (x 6 - x 2) = 0 := by
    calc (⟪F.N 4, x 3 - x 2⟫ * ⟪F.N 8, x 6 - x 2⟫ -
            ⟪F.N 8, x 3 - x 2⟫ * ⟪F.N 4, x 6 - x 2⟫) • (x 6 - x 2)
        = ⟪F.N 8, x 6 - x 2⟫ • (⟪F.N 4, x 3 - x 2⟫ • (x 6 - x 2)) -
          ⟪F.N 4, x 6 - x 2⟫ • (⟪F.N 8, x 3 - x 2⟫ • (x 6 - x 2)) := by
            rw [sub_smul, mul_smul, mul_smul]; module
      _ = ⟪F.N 8, x 6 - x 2⟫ • (⟪F.N 4, x 6 - x 2⟫ • (x 3 - x 2)) -
          ⟪F.N 4, x 6 - x 2⟫ • (⟪F.N 8, x 6 - x 2⟫ • (x 3 - x 2)) := by
            rw [h4_eq, h8_eq]
      _ = 0 := by module
  have hz := (smul_eq_zero.mp hcoeff).resolve_right h62_ne
  nlinarith

private lemma hs_persistTie_smul_N7 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    {p q : Fin 7} (hw4 : ⟪x p, a2w4 x F⟫ = ⟪x q, a2w4 x F⟫)
    (hE1 : ⟪x p, hp_E1 x⟫ = ⟪x q, hp_E1 x⟫) :
    ∃ c : ℝ, x p - x q = c • F.N 7 := by
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm1 : faceV3L4 F < 1 := (div_lt_one_of_neg hd).2 (by linarith)
  have hu_w4 : ⟪x p - x q, a2w4 x F⟫ = 0 := by rw [inner_sub_left, hw4, sub_self]
  have hu_E1 : ⟪x p - x q, x 6 - x 2⟫ = 0 := by
    dsimp only [hp_E1] at hE1
    rw [inner_sub_left, hE1, sub_self]
  rw [a2w4, inner_a236Seg, hu_E1, mul_zero, add_zero] at hu_w4
  have hu_E0 : ⟪x p - x q, x 3 - x 2⟫ = 0 :=
    (mul_eq_zero.mp hu_w4).resolve_left (sub_ne_zero.mpr hm1.ne')
  have h7_E0 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
  have h7_E1 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
  have hc0 : cross (x p - x q) (F.N 7) = 0 := by
    by_contra hne
    have hc3 : cross (x 3 - x 2) (cross (x p - x q) (F.N 7)) = 0 := by
      have h1 : ⟪x 3 - x 2, F.N 7⟫ = 0 := (real_inner_comm _ _).trans h7_E0
      have h2 : ⟪x 3 - x 2, x p - x q⟫ = 0 := (real_inner_comm _ _).trans hu_E0
      rw [hs_cross_cross_eq, h1, h2, zero_smul, zero_smul, sub_self]
    have hc6 : cross (x 6 - x 2) (cross (x p - x q) (F.N 7)) = 0 := by
      have h1 : ⟪x 6 - x 2, F.N 7⟫ = 0 := (real_inner_comm _ _).trans h7_E1
      have h2 : ⟪x 6 - x 2, x p - x q⟫ = 0 := (real_inner_comm _ _).trans hu_E1
      rw [hs_cross_cross_eq, h1, h2, zero_smul, zero_smul, sub_self]
    have hsm3' := hs_cross_eq_zero_smul (cross (x p - x q) (F.N 7)) (x 3 - x 2)
      (cross (x p - x q) (F.N 7)) hc3
    have hsm6' := hs_cross_eq_zero_smul (cross (x p - x q) (F.N 7)) (x 6 - x 2)
      (cross (x p - x q) (F.N 7)) hc6
    have haa : ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫ ≠ 0 :=
      inner_self_ne_zero.mpr hne
    have h_col : cross (x 3 - x 2) (x 6 - x 2) = 0 := by
      have h3c : x 3 - x 2 =
          (⟪cross (x p - x q) (F.N 7), x 3 - x 2⟫ /
            ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
            cross (x p - x q) (F.N 7) := by
        calc x 3 - x 2
            = (1 / ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
                (⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫ • (x 3 - x 2)) := by
                  rw [smul_smul, one_div_mul_cancel haa, one_smul]
          _ = (1 / ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
                (⟪cross (x p - x q) (F.N 7), x 3 - x 2⟫ • cross (x p - x q) (F.N 7)) := by
                  rw [hsm3']
          _ = _ := by rw [smul_smul, mul_comm, ← div_eq_mul_one_div]
      have h6c : x 6 - x 2 =
          (⟪cross (x p - x q) (F.N 7), x 6 - x 2⟫ /
            ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
            cross (x p - x q) (F.N 7) := by
        calc x 6 - x 2
            = (1 / ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
                (⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫ • (x 6 - x 2)) := by
                  rw [smul_smul, one_div_mul_cancel haa, one_smul]
          _ = (1 / ⟪cross (x p - x q) (F.N 7), cross (x p - x q) (F.N 7)⟫) •
                (⟪cross (x p - x q) (F.N 7), x 6 - x 2⟫ • cross (x p - x q) (F.N 7)) := by
                  rw [hsm6']
          _ = _ := by rw [smul_smul, mul_comm, ← div_eq_mul_one_div]
      rw [h3c, h6c]
      ext i; fin_cases i <;> simp [cross] <;> ring
    exact hs_cross_236_ne_zero F h4 h_col
  have h77 : ⟪F.N 7, F.N 7⟫ ≠ 0 := by
    intro h0
    have hN7 : F.N 7 = 0 := inner_self_eq_zero.mp h0
    have hneg : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 0) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 0 (by decide)
    rw [hN7, inner_zero_left] at hneg
    exact lt_irrefl 0 hneg
  have hsm := hs_cross_eq_zero_smul (F.N 7) (x p - x q) (F.N 7) hc0
  refine ⟨⟪F.N 7, x p - x q⟫ / ⟪F.N 7, F.N 7⟫, ?_⟩
  calc x p - x q
      = (1 / ⟪F.N 7, F.N 7⟫) • (⟪F.N 7, F.N 7⟫ • (x p - x q)) := by
          rw [smul_smul, one_div_mul_cancel h77, one_smul]
    _ = (1 / ⟪F.N 7, F.N 7⟫) • (⟪F.N 7, x p - x q⟫ • F.N 7) := by rw [← hsm]
    _ = (⟪F.N 7, x p - x q⟫ / ⟪F.N 7, F.N 7⟫) • F.N 7 := by
          rw [smul_smul, mul_comm, ← div_eq_mul_one_div]

private lemma hs_persistTie_06_smul (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h06 : ⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫) :
    ∃ c : ℝ, c < 0 ∧ x 0 - x 6 = c • F.N 7 := by
  obtain ⟨c, hc⟩ := hs_persistTie_smul_N7 F h4 h06.1 h06.2
  have h70 : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
    rw [← F.hN 7 (x 0) (x 6), F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 0 (by decide)
  rw [hc, real_inner_smul_right] at h70
  have h77 : 0 < ⟪F.N 7, F.N 7⟫ := by
    have hne : F.N 7 ≠ 0 := by
      intro h0
      have hneg := F.neg 7 0 (by decide)
      have h70' : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
        rw [← F.hN 7 (x 0) (x 6), F.zero 7 6 (by decide), sub_zero]; exact hneg
      rw [h0, inner_zero_left] at h70'
      exact lt_irrefl 0 h70'
    exact lt_of_le_of_ne real_inner_self_nonneg (inner_self_ne_zero.mpr hne).symm
  exact ⟨c, by nlinarith, hc⟩

private lemma hs_persistTie_50_smul (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h50 : ⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, hp_E1 x⟫ = ⟪x 0, hp_E1 x⟫) :
    ∃ c : ℝ, c ≠ 0 ∧ x 5 - x 0 = c • F.N 7 ∧ ⟪F.N 3, F.N 7⟫ = 0 := by
  obtain ⟨c, hc⟩ := hs_persistTie_smul_N7 F h4 h50.1 h50.2
  have h05 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [← F.hN 0 (x 5) (x 0), F.zero 0 0 (by decide), sub_zero]
    exact F.neg 0 5 (by decide)
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [hc, h0, zero_smul, inner_zero_right] at h05
    exact lt_irrefl 0 h05
  have h35 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 5) (x 0), F.zero 3 5 (by decide), F.zero 3 0 (by decide), sub_self]
  rw [hc, real_inner_smul_right] at h35
  exact ⟨c, hc_ne, hc, (mul_eq_zero.mp h35).resolve_left hc_ne⟩

private lemma hs_persistTie_35_smul (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h35 : ⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 3, hp_E1 x⟫ = ⟪x 5, hp_E1 x⟫) :
    ∃ c : ℝ, 0 < c ∧ x 3 - x 5 = c • F.N 7 ∧ ⟪F.N 3, F.N 7⟫ = 0 ∧ ⟪F.N 6, F.N 7⟫ = 0 := by
  obtain ⟨c, hc⟩ := hs_persistTie_smul_N7 F h4 h35.1 h35.2
  have h735 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [← F.hN 7 (x 3) (x 5), F.zero 7 3 (by decide), zero_sub, neg_pos]
    exact F.neg 7 5 (by decide)
  have h77 : 0 < ⟪F.N 7, F.N 7⟫ := by
    have hne : F.N 7 ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at h735
      exact lt_irrefl 0 h735
    exact lt_of_le_of_ne real_inner_self_nonneg (inner_self_ne_zero.mpr hne).symm
  have hc_pos : 0 < c := by
    rw [hc, real_inner_smul_right] at h735
    nlinarith
  have h3_35 : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [← F.hN 3 (x 3) (x 5), F.zero 3 3 (by decide), F.zero 3 5 (by decide), sub_self]
  have h6_35 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [← F.hN 6 (x 3) (x 5), F.zero 6 3 (by decide), F.zero 6 5 (by decide), sub_self]
  rw [hc, real_inner_smul_right] at h3_35 h6_35
  exact ⟨c, hc_pos, hc, (mul_eq_zero.mp h3_35).resolve_left hc_pos.ne',
    (mul_eq_zero.mp h6_35).resolve_left hc_pos.ne'⟩

/-! ## Common `SegLet` / interior positivity on `wall_cell0536_t4_40_46` -/

private lemma hs_t4_fac_pos (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ∃ l0 : ℝ, 0 < l0 ∧ l0 < 1 ∧
      ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ := by
  have hd3 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [← F.hN 3 (x 4) (x 6), F.zero 3 4 (by decide), zero_sub, neg_pos]
    exact F.neg 3 6 (by decide)
  have hd4 : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [← F.hN 4 (x 4) (x 3), F.zero 4 4 (by decide), zero_sub, neg_pos]
    exact F.neg 4 3 (by decide)
  have hd8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [← F.hN 8 (x 4) (x 0), F.zero 8 4 (by decide), zero_sub, neg_pos]
    exact F.neg 8 0 (by decide)
  have hu3 : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
    rw [← F.hN 3 (x 3) (x 2), F.zero 3 3 (by decide), zero_sub, neg_pos]
    exact F.neg 3 2 (by decide)
  have hu8 : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
    rw [← F.hN 8 (x 3) (x 2), F.zero 8 3 (by decide), zero_sub, neg_pos]
    exact F.neg 8 2 (by decide)
  have h42 : 0 < ⟪F.N 4, x 4 - x 2⟫ := by
    rw [← F.hN 4 (x 4) (x 2), F.zero 4 4 (by decide), zero_sub, neg_pos]
    exact F.neg 4 2 (by decide)
  set d3 := ⟪F.N 3, x 4 - x 6⟫
  set d4 := ⟪F.N 4, x 4 - x 3⟫
  set d8 := ⟪F.N 8, x 4 - x 0⟫
  set u3 := ⟪F.N 3, x 3 - x 2⟫
  set u4 := ⟪F.N 4, x 3 - x 2⟫
  set u8 := ⟪F.N 8, x 3 - x 2⟫
  set k := -u4 / d4
  have hk0 : 0 < k := div_pos (neg_pos.2 h4) hd4
  have hk1 : k < 1 := by
    rw [div_lt_one hd4]
    have hsum : d4 + u4 = ⟪F.N 4, x 4 - x 2⟫ := by
      simp only [d4, u4, ← inner_add_right]
      congr 1; abel
    linarith
  set W : ℝ³ := (u8 / d8) • (x 4 - x 0) + (u3 / d3) • (x 4 - x 6)
  set V : ℝ³ := (1 - k) • (x 3 - x 2) + k • (x 4 - x 2)
  have hV_eq : V = (x 3 - x 2) + k • (x 4 - x 3) := by
    simp only [V]
    ext j; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hN3_40 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
  have hN4_40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have hN4_46 : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
  have hN8_46 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [← F.hN 8 (x 4) (x 6), F.zero 8 4 (by decide), F.zero 8 6 (by decide), sub_self]
  have hN3_43 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [← F.hN 3 (x 4) (x 3), F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
  have hN8_43 : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
    rw [← F.hN 8 (x 4) (x 3), F.zero 8 4 (by decide), F.zero 8 3 (by decide), sub_self]
  set diff : ℝ³ := W - V
  have hdiff3 : ⟪F.N 3, diff⟫ = 0 := by
    simp only [diff, W, hV_eq, inner_sub_right, inner_add_right, real_inner_smul_right,
      hN3_40, hN3_43, mul_zero, add_zero, zero_add]
    dsimp only [d3, u3]
    simp only [inner_sub_right]
    have hd3_ne : ⟪F.N 3, x 4⟫ - ⟪F.N 3, x 6⟫ ≠ 0 := by
      rw [← inner_sub_right]; exact hd3.ne'
    field_simp; ring
  have hdiff4 : ⟪F.N 4, diff⟫ = 0 := by
    simp only [diff, W, hV_eq, inner_sub_right, inner_add_right, real_inner_smul_right,
      hN4_40, hN4_46, mul_zero, add_zero]
    dsimp only [k, d4, u4]
    simp only [inner_sub_right]
    have hd4_ne : ⟪F.N 4, x 4⟫ - ⟪F.N 4, x 3⟫ ≠ 0 := by
      rw [← inner_sub_right]; exact hd4.ne'
    field_simp; ring
  have hdiff8 : ⟪F.N 8, diff⟫ = 0 := by
    simp only [diff, W, hV_eq, inner_sub_right, inner_add_right, real_inner_smul_right,
      hN8_46, hN8_43, mul_zero, add_zero]
    dsimp only [d8, u8]
    simp only [inner_sub_right]
    have hd8_ne : ⟪F.N 8, x 4⟫ - ⟪F.N 8, x 0⟫ ≠ 0 := by
      rw [← inner_sub_right]; exact hd8.ne'
    field_simp; ring
  have hcr34_ne : cross (F.N 3) (F.N 4) ≠ 0 := by
    intro h0
    have hsm := hs_cross_eq_zero_smul (x 4 - x 3) (F.N 3) (F.N 4) h0
    simp only [real_inner_comm] at hsm
    rw [hN3_43, zero_smul] at hsm
    have hN3_0 : F.N 3 = 0 := by
      rcases smul_eq_zero.1 hsm.symm with h | h
      · exact absurd h hd4.ne'
      · exact h
    dsimp only [d3] at hd3
    rw [hN3_0, inner_zero_left] at hd3
    exact lt_irrefl 0 hd3
  have hcr_40 : cross (x 4 - x 0) (cross (F.N 3) (F.N 4)) = 0 := by
    rw [hs_cross_cross_eq]
    simp only [real_inner_comm, hN4_40, hN3_40, zero_smul, sub_zero]
  have hcr_diff : cross diff (cross (F.N 3) (F.N 4)) = 0 := by
    rw [hs_cross_cross_eq]
    simp only [real_inner_comm, hdiff4, hdiff3, zero_smul, sub_zero]
  have h8cr_ne : ⟪F.N 8, cross (F.N 3) (F.N 4)⟫ ≠ 0 := by
    intro h0
    have hsm := hs_cross_eq_zero_smul (F.N 8) (x 4 - x 0) (cross (F.N 3) (F.N 4)) hcr_40
    rw [h0, zero_smul] at hsm
    have hsm' := hsm.symm
    rcases smul_eq_zero.1 hsm'.symm with h | h
    · exact hd8.ne' h
    · exact hcr34_ne h
  have hdiff_zero : diff = 0 := by
    have hsm := hs_cross_eq_zero_smul (F.N 8) diff (cross (F.N 3) (F.N 4)) hcr_diff
    rw [hdiff8, zero_smul] at hsm
    exact (smul_eq_zero.1 hsm.symm).resolve_left h8cr_ne
  have hW_eq : W = V := sub_eq_zero.1 hdiff_zero
  set a := u8 / d8
  set b := u3 / d3
  have ha : 0 < a := div_pos hu8 hd8
  have hb : 0 < b := div_pos hu3 hd3
  set S := a + b
  have hS : 0 < S := add_pos ha hb
  refine ⟨b / S, div_pos hb hS, (div_lt_one hS).2 (by linarith), fun i => ?_⟩
  have hpt : (1 - b / S) • (x 4 - x 0) + (b / S) • (x 4 - x 6) = (1 / S) • W := by
    have hS_ne : S ≠ 0 := hS.ne'
    have h1 : 1 - b / S = a / S := by field_simp; ring
    rw [h1]
    ext j; simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b]
    ring
  rw [hpt, real_inner_smul_right, hW_eq]
  refine mul_pos (one_div_pos.2 hS) ?_
  fin_cases i
  · change 0 < ⟪-F.N 0, V⟫
    rw [inner_neg_left, neg_pos]
    simp only [V, inner_add_right, real_inner_smul_right]
    have h32 : ⟪F.N 0, x 3 - x 2⟫ < 0 := by
      rw [← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 3 (by decide)
    have h42' : ⟪F.N 0, x 4 - x 2⟫ < 0 := by
      rw [← F.hN 0 (x 4) (x 2), F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 4 (by decide)
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hk1) h32, mul_neg_of_pos_of_neg hk0 h42']
  · change 0 < ⟪-F.N 2, V⟫
    rw [inner_neg_left, neg_pos]
    simp only [V, inner_add_right, real_inner_smul_right]
    have h32 : ⟪F.N 2, x 3 - x 2⟫ < 0 := by
      rw [← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]; exact F.neg 2 3 (by decide)
    have h42' : ⟪F.N 2, x 4 - x 2⟫ < 0 := by
      rw [← F.hN 2 (x 4) (x 2), F.zero 2 2 (by decide), sub_zero]; exact F.neg 2 4 (by decide)
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hk1) h32, mul_neg_of_pos_of_neg hk0 h42']
  · change 0 < ⟪-F.N 5, V⟫
    rw [inner_neg_left, neg_pos]
    simp only [V, inner_add_right, real_inner_smul_right]
    have h32 : ⟪F.N 5, x 3 - x 2⟫ < 0 := by
      rw [← F.hN 5 (x 3) (x 2), F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
    have h42' : ⟪F.N 5, x 4 - x 2⟫ < 0 := by
      rw [← F.hN 5 (x 4) (x 2), F.zero 5 2 (by decide), sub_zero]; exact F.neg 5 4 (by decide)
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hk1) h32, mul_neg_of_pos_of_neg hk0 h42']
  · change 0 < ⟪-F.N 6, V⟫
    rw [inner_neg_left, neg_pos]
    simp only [V, inner_add_right, real_inner_smul_right]
    have h32 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 6 (x 3) (x 2), F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]
    have h42' : ⟪F.N 6, x 4 - x 2⟫ < 0 := by
      rw [← F.hN 6 (x 4) (x 2), F.zero 6 2 (by decide), sub_zero]; exact F.neg 6 4 (by decide)
    nlinarith [mul_neg_of_pos_of_neg hk0 h42']
  · change 0 < ⟪-F.N 7, V⟫
    rw [inner_neg_left, neg_pos]
    simp only [V, inner_add_right, real_inner_smul_right]
    have h32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h42' : ⟪F.N 7, x 4 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 4) (x 2), F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 4 (by decide)
    nlinarith [mul_neg_of_pos_of_neg hk0 h42']

private lemma hs_perturb_dir (F : S0xFac 9 s0x_S24 x) (w d : ℝ³) (S : Finset (Fin 9))
    (hS : ∀ t ∈ S, (0 < ⟪F.N t, w⟫ ∨ ⟪F.N t, w⟫ < 0)) :
    ∃ ε > 0, ∀ t ∈ S, ∀ e : ℝ, 0 < e → e ≤ ε →
      (0 < ⟪F.N t, w⟫ → 0 < ⟪F.N t, w + e • d⟫) ∧
      (⟪F.N t, w⟫ < 0 → ⟪F.N t, w + e • d⟫ < 0) := by
  have hterm : ∀ t : Fin 9, ∃ d_t > 0, t ∈ S → ∀ e : ℝ, 0 < e → e ≤ d_t →
      (0 < ⟪F.N t, w⟫ → 0 < ⟪F.N t, w + e • d⟫) ∧
      (⟪F.N t, w⟫ < 0 → ⟪F.N t, w + e • d⟫ < 0) := by
    intro t
    by_cases ht : t ∈ S
    · rcases hS t ht with hp | hn
      · refine ⟨⟪F.N t, w⟫ / (2 * (|⟪F.N t, d⟫| + 1)), div_pos hp (by positivity), fun _ e he0 hed => ⟨fun _ => ?_, fun h => absurd hp h.not_gt⟩⟩
        rw [inner_add_right, real_inner_smul_right]
        have h1 : |e * ⟪F.N t, d⟫| ≤ ⟪F.N t, w⟫ / 2 := by
          rw [abs_mul, abs_of_pos he0]
          calc e * |⟪F.N t, d⟫| ≤ (⟪F.N t, w⟫ / (2 * (|⟪F.N t, d⟫| + 1))) * (|⟪F.N t, d⟫| + 1) := by
                nlinarith [abs_nonneg ⟪F.N t, d⟫]
            _ = ⟪F.N t, w⟫ / 2 := by field_simp
        linarith [neg_abs_le (e * ⟪F.N t, d⟫)]
      · refine ⟨-⟪F.N t, w⟫ / (2 * (|⟪F.N t, d⟫| + 1)), div_pos (neg_pos.2 hn) (by positivity), fun _ e he0 hed => ⟨fun h => absurd hn h.not_gt, fun _ => ?_⟩⟩
        rw [inner_add_right, real_inner_smul_right]
        have h1 : |e * ⟪F.N t, d⟫| ≤ (-⟪F.N t, w⟫) / 2 := by
          rw [abs_mul, abs_of_pos he0]
          calc e * |⟪F.N t, d⟫| ≤ (-⟪F.N t, w⟫ / (2 * (|⟪F.N t, d⟫| + 1))) * (|⟪F.N t, d⟫| + 1) := by
                nlinarith [abs_nonneg ⟪F.N t, d⟫]
            _ = -⟪F.N t, w⟫ / 2 := by field_simp
        linarith [le_abs_self (e * ⟪F.N t, d⟫)]
    · exact ⟨1, zero_lt_one, fun h => absurd h ht⟩
  choose! dt hdt0 hdt using hterm
  refine ⟨Finset.univ.inf' Finset.univ_nonempty dt, ?_, fun t ht e he0 hed =>
    hdt t ht e he0 (hed.trans (Finset.inf'_le dt (Finset.mem_univ t)))⟩
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun t _ => hdt0 t

private lemma hs_not_crown65 (F : S0xFac 9 s0x_S24 x) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫)
    (h06 : ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≠ ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫)
    (h63 : ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≠ ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫)
    (h35 : ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≠ ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫)
    (h50 : ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≠ ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫) :
    ¬ (max ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
           ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≤
       min ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
           ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫) := by
  set w : ℝ³ := (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)
  have hx : Function.Injective x := EdgeViewLink.inj_of_fac24 F
  have hN0 : ⟪F.N 0, w⟫ < 0 := by simpa [wall_cell0536_t4_40_46, cellWallOf] using hfac 0
  have hN2 : ⟪F.N 2, w⟫ < 0 := by simpa [wall_cell0536_t4_40_46, cellWallOf] using hfac 1
  have hN5 : ⟪F.N 5, w⟫ < 0 := by simpa [wall_cell0536_t4_40_46, cellWallOf] using hfac 2
  have hN6 : ⟪F.N 6, w⟫ < 0 := by simpa [wall_cell0536_t4_40_46, cellWallOf] using hfac 3
  have hN7 : ⟪F.N 7, w⟫ < 0 := by simpa [wall_cell0536_t4_40_46, cellWallOf] using hfac 4
  have hN3 : 0 < ⟪F.N 3, w⟫ := by
    have h40 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
    have h46 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
      rw [← F.hN 3 (x 4) (x 6), F.zero 3 4 (by decide), zero_sub, neg_pos]; exact F.neg 3 6 (by decide)
    simp only [w, inner_add_right, real_inner_smul_right, h40, mul_zero, zero_add]
    exact mul_pos hl0 h46
  have hN8 : 0 < ⟪F.N 8, w⟫ := by
    have h46 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
      rw [← F.hN 8 (x 4) (x 6), F.zero 8 4 (by decide), F.zero 8 6 (by decide), sub_self]
    have h40 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
      rw [← F.hN 8 (x 4) (x 0), F.zero 8 4 (by decide), zero_sub, neg_pos]; exact F.neg 8 0 (by decide)
    simp only [w, inner_add_right, real_inner_smul_right, h46, mul_zero, add_zero]
    exact mul_pos (sub_pos.2 hl1) h40
  have hN4 : ⟪F.N 4, w⟫ = 0 := by
    have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    have h46 : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
    simp only [w, inner_add_right, real_inner_smul_right, h40, h46, mul_zero, add_zero]
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hN3; exact lt_irrefl 0 hN3
  have hN4_44 : 0 < ⟪F.N 4, F.N 4⟫ := by
    have hne : F.N 4 ≠ 0 := by
      intro h0
      have : ⟪F.N 4, x 4 - x 3⟫ = 0 := by rw [h0, inner_zero_left]
      have hpos : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
        rw [← F.hN 4 (x 4) (x 3), F.zero 4 4 (by decide), zero_sub, neg_pos]; exact F.neg 4 3 (by decide)
      linarith
    exact lt_of_le_of_ne real_inner_self_nonneg (inner_self_ne_zero.mpr hne).symm
  have hN1_40 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [← F.hN 1 (x 4) (x 0), F.zero 1 0 (by decide), sub_zero]; exact F.neg 1 4 (by decide)
  have hS0 : ∀ t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, w⟫ ∨ ⟪F.N t, w⟫ < 0 := by
    intro t ht
    fin_cases t <;> simp at ht
    · exact Or.inr hN0
    · exact Or.inr hN2
    · exact Or.inl hN3
    · exact Or.inr hN5
    · exact Or.inr hN6
    · exact Or.inr hN7
    · exact Or.inl hN8
  by_cases h1 : 0 ≤ ⟪F.N 1, w⟫
  · intro hcr
    have h06_lt : ⟪x 0, w⟫ < ⟪x 6, w⟫ :=
      lt_of_le_of_ne (le_trans (le_max_left _ _) (hcr.trans (min_le_left _ _))) h06
    have h05_lt : ⟪x 0, w⟫ < ⟪x 5, w⟫ :=
      lt_of_le_of_ne (le_trans (le_max_left _ _) (hcr.trans (min_le_right _ _))) h50.symm
    have h36_lt : ⟪x 3, w⟫ < ⟪x 6, w⟫ :=
      lt_of_le_of_ne (le_trans (le_max_right _ _) (hcr.trans (min_le_left _ _))) h63.symm
    have h35_lt : ⟪x 3, w⟫ < ⟪x 5, w⟫ :=
      lt_of_le_of_ne (le_trans (le_max_right _ _) (hcr.trans (min_le_right _ _))) h35
    have hS0' : ∀ t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, w⟫ ∨ ⟪F.N t, w⟫ < 0 := hS0
    obtain ⟨δ, hδ0, hδ⟩ := hs_perturb_dir F w (-(x 4 - x 0)) {0, 2, 3, 5, 6, 7, 8} hS0'
    have hδ_cr : ∃ δ' > 0, δ' ≤ δ ∧
        ⟪x 0, w + δ' • (-(x 4 - x 0))⟫ < ⟪x 6, w + δ' • (-(x 4 - x 0))⟫ ∧
        ⟪x 0, w + δ' • (-(x 4 - x 0))⟫ < ⟪x 5, w + δ' • (-(x 4 - x 0))⟫ ∧
        ⟪x 3, w + δ' • (-(x 4 - x 0))⟫ < ⟪x 6, w + δ' • (-(x 4 - x 0))⟫ ∧
        ⟪x 3, w + δ' • (-(x 4 - x 0))⟫ < ⟪x 5, w + δ' • (-(x 4 - x 0))⟫ := by
      have step : ∀ p q : Fin 7, ⟪x p, w⟫ < ⟪x q, w⟫ →
          ∃ d > 0, ∀ e : ℝ, 0 < e → e ≤ d → ⟪x p, w + e • (-(x 4 - x 0))⟫ < ⟪x q, w + e • (-(x 4 - x 0))⟫ := by
        intro p q hpq
        refine ⟨(⟪x q, w⟫ - ⟪x p, w⟫) / (2 * (|⟪x q - x p, x 4 - x 0⟫| + 1)), div_pos (sub_pos.2 hpq) (by positivity), fun e he0 hed => ?_⟩
        simp only [inner_add_right, real_inner_smul_right, inner_neg_right]
        have h1' : |e * ⟪x q - x p, x 4 - x 0⟫| ≤ (⟪x q, w⟫ - ⟪x p, w⟫) / 2 := by
          rw [abs_mul, abs_of_pos he0]
          calc e * |⟪x q - x p, x 4 - x 0⟫|
              ≤ ((⟪x q, w⟫ - ⟪x p, w⟫) / (2 * (|⟪x q - x p, x 4 - x 0⟫| + 1))) * (|⟪x q - x p, x 4 - x 0⟫| + 1) := by
                nlinarith [abs_nonneg ⟪x q - x p, x 4 - x 0⟫]
            _ = (⟪x q, w⟫ - ⟪x p, w⟫) / 2 := by field_simp
        rw [inner_sub_left] at h1'
        linarith [le_abs_self (e * (⟪x q, x 4 - x 0⟫ - ⟪x p, x 4 - x 0⟫))]
      obtain ⟨d1, hd1, h1'⟩ := step 0 6 h06_lt
      obtain ⟨d2, hd2, h2'⟩ := step 0 5 h05_lt
      obtain ⟨d3, hd3, h3'⟩ := step 3 6 h36_lt
      obtain ⟨d4, hd4, h4'⟩ := step 3 5 h35_lt
      set δ' := min δ (min d1 (min d2 (min d3 d4)))
      have hδ'0 : 0 < δ' := lt_min hδ0 (lt_min hd1 (lt_min hd2 (lt_min hd3 hd4)))
      refine ⟨δ', hδ'0, min_le_left _ _,
        h1' δ' hδ'0 (le_trans (min_le_right _ _) (min_le_left _ _)),
        h2' δ' hδ'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
        h3' δ' hδ'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))),
        h4' δ' hδ'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))⟩
    obtain ⟨δ', hδ'0, hδ'le, h06', h05', h36', h35'⟩ := hδ_cr
    set w1 : ℝ³ := w + δ' • (-(x 4 - x 0))
    have hw1_N1 : 0 < ⟪F.N 1, w1⟫ := by
      rw [inner_add_right, real_inner_smul_right, inner_neg_right]; nlinarith
    have hw1_N4 : ⟪F.N 4, w1⟫ = 0 := by
      have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
        rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
      rw [inner_add_right, real_inner_smul_right, inner_neg_right, hN4, h40, neg_zero, mul_zero, add_zero]
    have hS1 : ∀ t ∈ ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, w1⟫ ∨ ⟪F.N t, w1⟫ < 0 := by
      intro t ht
      fin_cases t <;> simp at ht
      · exact Or.inr ((hδ 0 (by decide) δ' hδ'0 hδ'le).2 hN0)
      · exact Or.inl hw1_N1
      · exact Or.inr ((hδ 2 (by decide) δ' hδ'0 hδ'le).2 hN2)
      · exact Or.inl ((hδ 3 (by decide) δ' hδ'0 hδ'le).1 hN3)
      · exact Or.inr ((hδ 5 (by decide) δ' hδ'0 hδ'le).2 hN5)
      · exact Or.inr ((hδ 6 (by decide) δ' hδ'0 hδ'le).2 hN6)
      · exact Or.inr ((hδ 7 (by decide) δ' hδ'0 hδ'le).2 hN7)
      · exact Or.inl ((hδ 8 (by decide) δ' hδ'0 hδ'le).1 hN8)
    obtain ⟨ε, hε0, hε⟩ := hs_perturb_dir F w1 (F.N 4) {0, 1, 2, 3, 5, 6, 7, 8} hS1
    have hε_cr : ∃ ε' > 0, ε' ≤ ε ∧
        ⟪x 0, w1 + ε' • F.N 4⟫ ≤ ⟪x 6, w1 + ε' • F.N 4⟫ ∧
        ⟪x 0, w1 + ε' • F.N 4⟫ ≤ ⟪x 5, w1 + ε' • F.N 4⟫ ∧
        ⟪x 3, w1 + ε' • F.N 4⟫ ≤ ⟪x 6, w1 + ε' • F.N 4⟫ ∧
        ⟪x 3, w1 + ε' • F.N 4⟫ ≤ ⟪x 5, w1 + ε' • F.N 4⟫ := by
      have step : ∀ p q : Fin 7, ⟪x p, w1⟫ < ⟪x q, w1⟫ →
          ∃ d > 0, ∀ e : ℝ, 0 < e → e ≤ d → ⟪x p, w1 + e • F.N 4⟫ ≤ ⟪x q, w1 + e • F.N 4⟫ := by
        intro p q hpq
        refine ⟨(⟪x q, w1⟫ - ⟪x p, w1⟫) / (2 * (|⟪x q - x p, F.N 4⟫| + 1)), div_pos (sub_pos.2 hpq) (by positivity), fun e he0 hed => ?_⟩
        simp only [inner_add_right, real_inner_smul_right]
        have h1' : |e * ⟪x q - x p, F.N 4⟫| ≤ (⟪x q, w1⟫ - ⟪x p, w1⟫) / 2 := by
          rw [abs_mul, abs_of_pos he0]
          calc e * |⟪x q - x p, F.N 4⟫|
              ≤ ((⟪x q, w1⟫ - ⟪x p, w1⟫) / (2 * (|⟪x q - x p, F.N 4⟫| + 1))) * (|⟪x q - x p, F.N 4⟫| + 1) := by
                nlinarith [abs_nonneg ⟪x q - x p, F.N 4⟫]
            _ = (⟪x q, w1⟫ - ⟪x p, w1⟫) / 2 := by field_simp
        rw [inner_sub_left] at h1'
        linarith [neg_abs_le (e * (⟪x q, F.N 4⟫ - ⟪x p, F.N 4⟫))]
      obtain ⟨d1, hd1, h1'⟩ := step 0 6 h06'
      obtain ⟨d2, hd2, h2'⟩ := step 0 5 h05'
      obtain ⟨d3, hd3, h3'⟩ := step 3 6 h36'
      obtain ⟨d4, hd4, h4'⟩ := step 3 5 h35'
      set ε' := min ε (min d1 (min d2 (min d3 d4)))
      have hε'0 : 0 < ε' := lt_min hε0 (lt_min hd1 (lt_min hd2 (lt_min hd3 hd4)))
      refine ⟨ε', hε'0, min_le_left _ _,
        h1' ε' hε'0 (le_trans (min_le_right _ _) (min_le_left _ _)),
        h2' ε' hε'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
        h3' ε' hε'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))),
        h4' ε' hε'0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))⟩
    obtain ⟨ε', hε'0, hε'le, h06'', h05'', h36'', h35''⟩ := hε_cr
    set w2 : ℝ³ := w1 + ε' • F.N 4
    have ha : CellAt F U_A2 D_A2 w2 := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · fin_cases t <;> dsimp only <;> first
          | exact absurd ht (by decide)
          | exact (hε 1 (by decide) ε' hε'0 hε'le).1 hw1_N1
          | exact (hε 3 (by decide) ε' hε'0 hε'le).1 ((hδ 3 (by decide) δ' hδ'0 hδ'le).1 hN3)
          | (change 0 < ⟪F.N 4, w2⟫; rw [inner_add_right, real_inner_smul_right, hw1_N4, zero_add]; exact mul_pos hε'0 hN4_44)
          | exact (hε 8 (by decide) ε' hε'0 hε'le).1 ((hδ 8 (by decide) δ' hδ'0 hδ'le).1 hN8)
      · fin_cases t <;> dsimp only <;> first
          | exact absurd ht (by decide)
          | exact (hε 0 (by decide) ε' hε'0 hε'le).2 ((hδ 0 (by decide) δ' hδ'0 hδ'le).2 hN0)
          | exact (hε 2 (by decide) ε' hε'0 hε'le).2 ((hδ 2 (by decide) δ' hδ'0 hδ'le).2 hN2)
          | exact (hε 5 (by decide) ε' hε'0 hε'le).2 ((hδ 5 (by decide) δ' hδ'0 hδ'le).2 hN5)
          | exact (hε 6 (by decide) ε' hε'0 hε'le).2 ((hδ 6 (by decide) δ' hδ'0 hδ'le).2 hN6)
          | exact (hε 7 (by decide) ε' hε'0 hε'le).2 ((hδ 7 (by decide) δ' hδ'0 hδ'le).2 hN7)
    have hnb := cA2_not_back_03_56 F ha
    exact hnb (max_le (le_min h05'' h06'') (le_min h35'' h36''))
  · push Not at h1
    have hg : CellLe F Cell0234.U0536 Cell0234.Dn0536 w := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · fin_cases t <;> dsimp only <;> first | exact absurd ht (by decide) | exact hN3.le | exact hN4.symm.le | exact hN8.le
      · fin_cases t <;> dsimp only <;> first | exact absurd ht (by decide) | exact hN0.le | exact h1.le | exact hN2.le | exact hN5.le | exact hN6.le | exact hN7.le
    have hS1 : ∀ t ∈ ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, w⟫ ∨ ⟪F.N t, w⟫ < 0 := by
      intro t ht
      fin_cases t <;> simp at ht
      · exact Or.inr hN0
      · exact Or.inr h1
      · exact Or.inr hN2
      · exact Or.inl hN3
      · exact Or.inr hN5
      · exact Or.inr hN6
      · exact Or.inr hN7
      · exact Or.inl hN8
    obtain ⟨ε, hε0, hε⟩ := hs_perturb_dir F w (F.N 4) {0, 1, 2, 3, 5, 6, 7, 8} hS1
    set w2 : ℝ³ := w + ε • F.N 4
    have ha : CellAt F Cell0234.U0536 Cell0234.Dn0536 w2 := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · fin_cases t <;> dsimp only <;> first
          | exact absurd ht (by decide)
          | exact (hε 3 (by decide) ε hε0 le_rfl).1 hN3
          | (change 0 < ⟪F.N 4, w2⟫; rw [inner_add_right, real_inner_smul_right, hN4, zero_add]; exact mul_pos hε0 hN4_44)
          | exact (hε 8 (by decide) ε hε0 le_rfl).1 hN8
      · fin_cases t <;> dsimp only <;> first
          | exact absurd ht (by decide)
          | exact (hε 0 (by decide) ε hε0 le_rfl).2 hN0
          | exact (hε 1 (by decide) ε hε0 le_rfl).2 h1
          | exact (hε 2 (by decide) ε hε0 le_rfl).2 hN2
          | exact (hε 5 (by decide) ε hε0 le_rfl).2 hN5
          | exact (hε 6 (by decide) ε hε0 le_rfl).2 hN6
          | exact (hε 7 (by decide) ε hε0 le_rfl).2 hN7
    have hfd := T24.FrontDiag.front_diag_0536 F hx ha hg hw0
    intro hcr
    obtain ⟨p, hp, hpos⟩ := hfd
    fin_cases hp <;> simp [Cell0234.c0536, Matrix.cons_val, inner_sub_left] at hpos
    · linarith [le_max_left ⟪x 0, w⟫ ⟪x 3, w⟫, min_le_left ⟪x 6, w⟫ ⟪x 5, w⟫]
    · linarith [le_max_left ⟪x 0, w⟫ ⟪x 3, w⟫, min_le_right ⟪x 6, w⟫ ⟪x 5, w⟫]
    · linarith [le_max_right ⟪x 0, w⟫ ⟪x 3, w⟫, min_le_left ⟪x 6, w⟫ ⟪x 5, w⟫]
    · linarith [le_max_right ⟪x 0, w⟫ ⟪x 3, w⟫, min_le_right ⟪x 6, w⟫ ⟪x 5, w⟫]

private lemma hs_perturb_off_ties (F : S0xFac 9 s0x_S24 x) {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    {m : ℕ} (vs : Fin m → ℝ³)
    (hvs : ∀ k : Fin m, ⟪vs k, x 4 - x 0⟫ ≠ ⟪vs k, x 4 - x 6⟫ ∨
      ⟪vs k, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠ 0) :
    ∃ l1 : ℝ, 0 < l1 ∧ l1 < 1 ∧
      (∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫) ∧
      (∀ k : Fin m, ⟪vs k, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠ 0) := by
  set E0 := x 4 - x 0
  set E1 := x 4 - x 6
  set w0 := (1 - l0) • E0 + l0 • E1
  have hfac_d : ∀ i : Fin 5, ∃ d > 0, ∀ l : ℝ, |l - l0| < d →
      0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l) • E0 + l • E1⟫ := by
    intro i
    set a := ⟪(wall_cell0536_t4_40_46 F).fac i, E0⟫
    set b := ⟪(wall_cell0536_t4_40_46 F).fac i, E1⟫
    have hval : 0 < (1 - l0) * a + l0 * b := by
      simpa only [w0, inner_add_right, real_inner_smul_right] using hfac i
    refine ⟨((1 - l0) * a + l0 * b) / (2 * (|b - a| + 1)), div_pos hval (by positivity), fun l hl => ?_⟩
    simp only [inner_add_right, real_inner_smul_right]
    have h1 : |(l - l0) * (b - a)| < ((1 - l0) * a + l0 * b) / 2 := by
      rw [abs_mul]
      calc |l - l0| * |b - a|
          < (((1 - l0) * a + l0 * b) / (2 * (|b - a| + 1))) * (|b - a| + 1) := by
            nlinarith [abs_nonneg (b - a), abs_nonneg (l - l0)]
        _ = ((1 - l0) * a + l0 * b) / 2 := by field_simp
    have hid : (1 - l) * a + l * b = ((1 - l0) * a + l0 * b) + (l - l0) * (b - a) := by ring
    linarith [neg_abs_le ((l - l0) * (b - a))]
  choose! d hd0 hd using hfac_d
  set δ := min (min l0 (1 - l0)) (Finset.univ.inf' Finset.univ_nonempty d)
  have hδ0 : 0 < δ := by
    simp only [δ, lt_min_iff, Finset.lt_inf'_iff Finset.univ_nonempty]
    exact ⟨⟨hl0, sub_pos.2 hl1⟩, fun i _ => hd0 i⟩
  let S : Finset ℝ := Finset.univ.image (fun k : Fin m =>
    -⟪vs k, E0⟫ / (⟪vs k, E1⟫ - ⟪vs k, E0⟫))
  have hne : (Set.Ioo (l0 - δ) (l0 + δ) \ (S : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (by linarith)).sdiff S.finite_toSet).nonempty
  obtain ⟨l1, ⟨hl1_lo, hl1_hi⟩, hl1S⟩ := hne
  have hdist : |l1 - l0| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨l1, ?_, ?_, fun i => hd i l1 ?_, fun k hk => ?_⟩
  · linarith [min_le_left (min l0 (1 - l0)) (Finset.univ.inf' Finset.univ_nonempty d), min_le_left l0 (1 - l0)]
  · linarith [min_le_left (min l0 (1 - l0)) (Finset.univ.inf' Finset.univ_nonempty d), min_le_right l0 (1 - l0)]
  · exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (Finset.inf'_le d (Finset.mem_univ i)))
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hk
    rcases hvs k with hne_e | hne_w
    · have hsub : ⟪vs k, E1⟫ - ⟪vs k, E0⟫ ≠ 0 := sub_ne_zero.2 hne_e.symm
      have hl1_eq : l1 = -⟪vs k, E0⟫ / (⟪vs k, E1⟫ - ⟪vs k, E0⟫) := by
        have hlin : ⟪vs k, E0⟫ + l1 * (⟪vs k, E1⟫ - ⟪vs k, E0⟫) = 0 := by linarith
        field_simp [hsub]; linarith
      exact hl1S (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hl1_eq.symm⟩))
    · have hsub : ⟪vs k, E1⟫ - ⟪vs k, E0⟫ = 0 := by
        by_contra hne_e
        have hlin : ⟪vs k, E0⟫ + l1 * (⟪vs k, E1⟫ - ⟪vs k, E0⟫) = 0 := by linarith
        have hl1_eq : l1 = -⟪vs k, E0⟫ / (⟪vs k, E1⟫ - ⟪vs k, E0⟫) := by
          field_simp [hne_e]; linarith
        exact hl1S (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hl1_eq.symm⟩))
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hne_w
      apply hne_w
      have h00 : ⟪vs k, E0⟫ = ⟪vs k, E1⟫ := by linarith
      rw [← h00] at hk
      ring_nf at hk
      rw [← h00]
      ring_nf
      exact hk

private lemma hs_perp_E0_E1_smul_N4 (F : S0xFac 9 s0x_S24 x) {v : ℝ³}
    (hv0 : ⟪v, x 4 - x 0⟫ = 0) (hv1 : ⟪v, x 4 - x 6⟫ = 0) :
    ∃ t : ℝ, v = t • F.N 4 := by
  have hE0_ne : x 4 - x 0 ≠ 0 := by
    intro h
    exact (EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 0) (sub_eq_zero.mp h)
  have hE01_npar : cross (x 4 - x 0) (x 4 - x 6) ≠ 0 := by
    intro h
    have hsm := hs_cross_eq_zero_smul (x 4 - x 0) (x 4 - x 0) (x 4 - x 6) h
    have hN3_40 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
    have hN3_46 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
      rw [← F.hN 3 (x 4) (x 6), F.zero 3 4 (by decide), zero_sub, neg_pos]
      exact F.neg 3 6 (by decide)
    have hN3_sm := congrArg (fun z : ℝ³ => ⟪F.N 3, z⟫) hsm
    simp only [real_inner_smul_right, hN3_40, mul_zero] at hN3_sm
    have h00_pos : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr hE0_ne
    nlinarith
  have hv_cr : cross v (cross (x 4 - x 0) (x 4 - x 6)) = 0 := by
    rw [hs_cross_cross_eq, hv1, hv0, zero_smul, zero_smul, sub_self]
  have hN4_40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have hN4_46 : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
  have hN4_cr : cross (F.N 4) (cross (x 4 - x 0) (x 4 - x 6)) = 0 := by
    rw [hs_cross_cross_eq, hN4_46, hN4_40, zero_smul, zero_smul, sub_self]
  set c406 := cross (x 4 - x 0) (x 4 - x 6)
  have hcv := hs_cross_eq_zero_smul c406 v c406 hv_cr
  have hc4 := hs_cross_eq_zero_smul c406 (F.N 4) c406 hN4_cr
  have hN4_c406_ne : ⟪c406, F.N 4⟫ ≠ 0 := by
    intro h0
    have hN4_0 : ⟪c406, c406⟫ • F.N 4 = 0 := by rw [← hc4, h0, zero_smul]
    have hc406_pos : ⟪c406, c406⟫ ≠ 0 := (real_inner_self_pos.mpr hE01_npar).ne'
    have hN4_eq0 : F.N 4 = 0 := (smul_eq_zero.mp hN4_0).resolve_left hc406_pos
    have hneg : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
      rw [← F.hN 4 (x 1) (x 0), F.zero 4 0 (by decide), sub_zero]
      exact F.neg 4 1 (by decide)
    rw [hN4_eq0, inner_zero_left] at hneg
    linarith
  refine ⟨⟪c406, v⟫ / ⟪c406, F.N 4⟫, ?_⟩
  have hc406_pos : ⟪c406, c406⟫ ≠ 0 := (real_inner_self_pos.mpr hE01_npar).ne'
  apply smul_right_injective ℝ³ hc406_pos
  calc ⟪c406, c406⟫ • v = ⟪c406, v⟫ • c406 := hcv.symm
    _ = (⟪c406, v⟫ / ⟪c406, F.N 4⟫) • (⟪c406, F.N 4⟫ • c406) := by
        rw [smul_smul, div_mul_cancel₀ _ hN4_c406_ne]
    _ = (⟪c406, v⟫ / ⟪c406, F.N 4⟫) • (⟪c406, c406⟫ • F.N 4) := by rw [hc4]
    _ = ⟪c406, c406⟫ • ((⟪c406, v⟫ / ⟪c406, F.N 4⟫) • F.N 4) := smul_comm _ _ _

private lemma hs_not_both_63_50_perp (F : S0xFac 9 s0x_S24 x) :
    ¬ ((⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0) ∧
       (⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0)) := by
  rintro ⟨⟨h63_0, h63_1⟩, ⟨h50_0, h50_1⟩⟩
  obtain ⟨s, hs⟩ := hs_perp_E0_E1_smul_N4 F h63_0 h63_1
  obtain ⟨t, ht⟩ := hs_perp_E0_E1_smul_N4 F h50_0 h50_1
  have ht_ne : t ≠ 0 := by
    intro h0
    have : x 5 - x 0 = 0 := by rw [ht, h0, zero_smul]
    exact (EdgeViewLink.inj_of_fac24 F).ne (by decide : (5 : Fin 7) ≠ 0) (sub_eq_zero.mp this)
  have hN3_50 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [← F.hN 3 (x 5) (x 0), F.zero 3 5 (by decide), F.zero 3 0 (by decide), sub_self]
  have hN3_N4 : ⟪F.N 3, F.N 4⟫ = 0 := by
    rw [ht, real_inner_smul_right] at hN3_50
    exact (mul_eq_zero.mp hN3_50).resolve_left ht_ne
  have hN3_63 : ⟪F.N 3, x 6 - x 3⟫ < 0 := by
    rw [← F.hN 3 (x 6) (x 3), F.zero 3 3 (by decide), sub_zero]
    exact F.neg 3 6 (by decide)
  rw [hs, real_inner_smul_right, hN3_N4, mul_zero] at hN3_63
  linarith

private lemma hs_not_crown06_of_63_perp (F : S0xFac 9 s0x_S24 x)
    (h63_1 : ⟪x 6 - x 3, x 4 - x 6⟫ = 0) :
    ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ < min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) := by
  intro hcr
  have h46_ne : x 4 - x 6 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 6))
  have hpos : 0 < ⟪x 4 - x 6, x 4 - x 3⟫ := by
    have heq : x 4 - x 3 = (x 4 - x 6) + (x 6 - x 3) := by abel
    have h16 : ⟪x 4 - x 6, x 6 - x 3⟫ = 0 := by rw [real_inner_comm]; exact h63_1
    rw [heq, inner_add_right, h16, add_zero]
    exact real_inner_self_pos.mpr h46_ne
  rw [inner_sub_left] at hpos
  linarith [le_max_right ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫,
    min_le_right ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫]

private lemma hs_perturb_off_ties_with (F : S0xFac 9 s0x_S24 x) {l0 : ℝ} (hl0 : 0 < l0) (hl1 : l0 < 1)
    (hfac : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    (u : ℝ³) (hu : 0 < ⟪u, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫)
    {m : ℕ} (vs : Fin m → ℝ³)
    (hvs : ∀ k : Fin m, ⟪vs k, x 4 - x 0⟫ ≠ ⟪vs k, x 4 - x 6⟫ ∨
      ⟪vs k, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠ 0) :
    ∃ l1 : ℝ, 0 < l1 ∧ l1 < 1 ∧
      (∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫) ∧
      0 < ⟪u, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ∧
      (∀ k : Fin m, ⟪vs k, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠ 0) := by
  set E0 := x 4 - x 0
  set E1 := x 4 - x 6
  set w0 := (1 - l0) • E0 + l0 • E1
  have hpos_open : ∀ v : ℝ³, 0 < ⟪v, w0⟫ → ∃ e > 0, ∀ l : ℝ, |l - l0| < e →
      0 < ⟪v, (1 - l) • E0 + l • E1⟫ := by
    intro v hv
    refine ⟨⟪v, w0⟫ / (2 * (|⟪v, E1 - E0⟫| + 1)), div_pos hv (by positivity), fun l hl => ?_⟩
    have hdiff : (1 - l) • E0 + l • E1 = w0 + (l - l0) • (E1 - E0) := by
      dsimp [w0, E0, E1]; module
    rw [hdiff, inner_add_right, real_inner_smul_right]
    have hbd : |(l - l0) * ⟪v, E1 - E0⟫| ≤ ⟪v, w0⟫ / 2 := by
      rw [abs_mul]
      calc |l - l0| * |⟪v, E1 - E0⟫|
          ≤ (⟪v, w0⟫ / (2 * (|⟪v, E1 - E0⟫| + 1))) * (|⟪v, E1 - E0⟫| + 1) := by
            refine mul_le_mul hl.le (by linarith [abs_nonneg ⟪v, E1 - E0⟫]) (abs_nonneg _) (by positivity)
        _ = ⟪v, w0⟫ / 2 := by field_simp
    linarith [neg_abs_le ((l - l0) * ⟪v, E1 - E0⟫)]
  choose ef hef_pos hef using fun i : Fin 5 => hpos_open _ (hfac i)
  obtain ⟨eu, heu_pos, heu⟩ := hpos_open u hu
  have he_min : ∃ e > 0, e ≤ l0 ∧ e ≤ 1 - l0 ∧ e ≤ eu ∧ ∀ i : Fin 5, e ≤ ef i := by
    refine ⟨min (min l0 (1 - l0)) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
      exact ⟨⟨hl0, sub_pos.mpr hl1⟩, heu_pos, hef_pos⟩
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · intro i
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i)))
  obtain ⟨e, he0, hel0, hel1, heu_le, hef_le⟩ := he_min
  let roots : Finset ℝ := Finset.image (fun k : Fin m =>
    if ⟪vs k, E1 - E0⟫ = 0 then l0
    else l0 - ⟪vs k, w0⟫ / ⟪vs k, E1 - E0⟫) Finset.univ
  have hinf : (Set.Ioo l0 (l0 + e)).Infinite := Set.Ioo_infinite (lt_add_of_pos_right l0 he0)
  obtain ⟨l1, hl1_Ioo, hl1_nmem⟩ := hinf.exists_notMem_finset roots
  have hl1_dist : |l1 - l0| < e := by
    rw [abs_of_pos (sub_pos.mpr hl1_Ioo.1)]
    linarith [hl1_Ioo.2]
  refine ⟨l1, lt_trans hl0 hl1_Ioo.1, by linarith [hl1_Ioo.2],
    fun i => hef i l1 (lt_of_lt_of_le hl1_dist (hef_le i)),
    heu l1 (lt_of_lt_of_le hl1_dist heu_le), fun k => ?_⟩
  have hdiff : (1 - l1) • E0 + l1 • E1 = w0 + (l1 - l0) • (E1 - E0) := by
    dsimp [w0, E0, E1]; module
  rw [hdiff, inner_add_right, real_inner_smul_right]
  by_cases hpar : ⟪vs k, E1 - E0⟫ = 0
  · rw [hpar, mul_zero, add_zero]
    rcases hvs k with hne | hnz
    · exfalso; apply hne; rw [inner_sub_right, sub_eq_zero] at hpar; exact hpar.symm
    · exact hnz
  · intro hzero
    apply hl1_nmem
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    simp only [hpar, ↓reduceIte]
    have hsub : l1 - l0 = -(⟪vs k, w0⟫ / ⟪vs k, E1 - E0⟫) := by
      rw [← neg_div]; field_simp [hpar]; linarith
    linarith

/-- Under `oblX6 x 3 < oblX6 x 4`, Lemma M `x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)`
satisfies `σ < 1`. -/
private lemma hs_sigma_lt_one (F : S0xFac 9 s0x_S24 x) (hc34 : oblX6 x 3 < oblX6 x 4) :
    ∃ σ τ : ℝ, 0 < σ ∧ 0 < τ ∧ 1 < σ + τ ∧ σ < 1 ∧
      x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) := by
  obtain ⟨σ, τ, hσ0, hτ0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  let T := M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hdet : det24 x ≠ 0 := by
    intro h; rw [oblX6, h, div_zero] at hc4; exact lt_irrefl 0 hc4
  have hX6_lin : ∀ v : Fin 7, oblX6 x v =
      vol3 (x 0 - x 1) (x 2 - x 1) (x v - x 1) / det24 x := fun _ => rfl
  have hX6_3 : oblX6 x 3 = σ * oblX6 x 4 + τ * oblX6 x 5 := by
    have hv : x 3 - x 1 = σ • (x 4 - x 1) + τ • (x 5 - x 1) + (1 - σ - τ) • (x 0 - x 1) := by
      have h1 : x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) := by abel
      have h4 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      have h5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      rw [h1, h4, h5] at hdec
      calc x 3 - x 1 = (x 3 - x 1 - (x 0 - x 1)) + (x 0 - x 1) := by abel
        _ = σ • (x 4 - x 1 - (x 0 - x 1)) + τ • (x 5 - x 1 - (x 0 - x 1)) + (x 0 - x 1) := by rw [hdec]
        _ = σ • (x 4 - x 1) + τ • (x 5 - x 1) + (1 - σ - τ) • (x 0 - x 1) := by module
    have hvol : vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) =
        σ * vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) +
        τ * vol3 (x 0 - x 1) (x 2 - x 1) (x 5 - x 1) := by
      rw [hv]
      simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hX6_lin 3, hX6_lin 4, hX6_lin 5, hvol]
    field_simp [hdet]
  have hσ_lt : σ < 1 := by
    have h1 : σ * oblX6 x 4 < oblX6 x 4 := by nlinarith
    exact (mul_lt_iff_lt_one_left hc4).mp h1
  exact ⟨σ, τ, hσ0, hτ0, hst, hσ_lt, hdec⟩
/-! ## `w_K` (`C164K` direction) and its facet signs -/

private noncomputable def hs_wK (x : Fin 7 → ℝ³) : ℝ³ :=
  Fibre236.h236 x 4 • (x 4 - x 0) + (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6)

private lemma hs_wK_eq (x : Fin 7 → ℝ³) :
    hs_wK x = Fibre236.h236 x 0 • (x 4 - x 6) - Fibre236.h236 x 4 • (x 0 - x 6) := by
  dsimp [hs_wK]; module

private lemma hs_inner_wK_43 (x : Fin 7 → ℝ³) :
    ⟪hs_wK x, x 4 - x 3⟫ = C164K x := by
  rw [hs_wK_eq, C164K]

private lemma hs_N7_wK_zero (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ⟪F.N 7, hs_wK x⟫ = 0 := by
  let T := M4.type24OfFac F
  have hne : cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := hs_cross_236_ne_zero F h4
  have hN7_cr : cross (F.N 7) (cross (x 3 - x 2) (x 6 - x 2)) = 0 := by
    have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
    rw [hs_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
  have heta_cr : cross (Fibre236.eta236Vec x) (cross (x 3 - x 2) (x 6 - x 2)) = 0 := by
    have he3 : Fibre236.eta236 x (x 3 - x 2) = 0 := by
      rw [Fibre236.eta236_diff T 3 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.2, sub_self]
    have he6 : Fibre236.eta236 x (x 6 - x 2) = 0 := by
      rw [Fibre236.eta236_diff T 6 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.1, sub_self]
    rw [hs_cross_cross_eq]
    change ⟪Fibre236.eta236Vec x, x 6 - x 2⟫ • (x 3 - x 2) -
      ⟪Fibre236.eta236Vec x, x 3 - x 2⟫ • (x 6 - x 2) = 0
    have h1 : ⟪Fibre236.eta236Vec x, x 3 - x 2⟫ = 0 := he3
    have h2 : ⟪Fibre236.eta236Vec x, x 6 - x 2⟫ = 0 := he6
    rw [h1, h2, zero_smul, zero_smul, sub_self]
  set c236 := cross (x 3 - x 2) (x 6 - x 2)
  have hsmN := hs_cross_eq_zero_smul c236 (F.N 7) c236 hN7_cr
  have hsmE := hs_cross_eq_zero_smul c236 (Fibre236.eta236Vec x) c236 heta_cr
  have heta_wK : Fibre236.eta236 x (hs_wK x) = 0 := by
    rw [hs_wK_eq]
    change ⟪Fibre236.eta236Vec x, Fibre236.h236 x 0 • (x 4 - x 6) - Fibre236.h236 x 4 • (x 0 - x 6)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have d46 : Fibre236.eta236 x (x 4 - x 6) = Fibre236.h236 x 6 - Fibre236.h236 x 4 := Fibre236.eta236_diff T 4 6
    have d06 : Fibre236.eta236 x (x 0 - x 6) = Fibre236.h236 x 6 - Fibre236.h236 x 0 := Fibre236.eta236_diff T 0 6
    change Fibre236.h236 x 0 * Fibre236.eta236 x (x 4 - x 6) - Fibre236.h236 x 4 * Fibre236.eta236 x (x 0 - x 6) = 0
    rw [d46, d06, (Fibre236.h236_vals T).2.2.2.1]
    ring
  have hc_pos : ⟪c236, c236⟫ ≠ 0 := (real_inner_self_pos.mpr hne).ne'
  have hEc_ne : ⟪c236, Fibre236.eta236Vec x⟫ ≠ 0 := by
    intro h0
    have hE0 : ⟪c236, c236⟫ • Fibre236.eta236Vec x = 0 := by rw [← hsmE, h0, zero_smul]
    have hEv : Fibre236.eta236Vec x = 0 := (smul_eq_zero.mp hE0).resolve_left hc_pos
    exact Fibre236.eta236Vec_ne_zero T.det_ne hEv
  have hN_eq : F.N 7 = (⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫) • Fibre236.eta236Vec x := by
    apply smul_right_injective ℝ³ hc_pos
    calc ⟪c236, c236⟫ • F.N 7 = ⟪c236, F.N 7⟫ • c236 := hsmN.symm
      _ = (⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫) • (⟪c236, Fibre236.eta236Vec x⟫ • c236) := by
          rw [smul_smul, div_mul_cancel₀ _ hEc_ne]
      _ = (⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫) • (⟪c236, c236⟫ • Fibre236.eta236Vec x) := by
          rw [hsmE]
      _ = ⟪c236, c236⟫ • ((⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫) • Fibre236.eta236Vec x) :=
          smul_comm _ _ _
  rw [hN_eq, real_inner_smul_left]
  change (⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫) * Fibre236.eta236 x (hs_wK x) = 0
  rw [heta_wK, mul_zero]

private lemma hs_N0_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪-F.N 0, hs_wK x⟫ := by
  let T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hw34 : 1 < omega3 x * omega4 x := omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hk0 : 0 < ⟪-F.N 0, x 6 - x 1⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 0 (x 6) (x 1), F.zero 0 1 (by decide), sub_zero]
    exact F.neg 0 6 (by decide)
  have hN0_eq : ∀ v : Fin 7, ⟪-F.N 0, x v - x 1⟫ = oblX6 x v * ⟪-F.N 0, x 6 - x 1⟫ := by
    intro v
    have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
        oblX6 x v • (x 6 - x 1) := by rw [T.rep v]; abel
    have h00 : ⟪-F.N 0, x 0 - x 1⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 0 (x 0) (x 1), F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self, neg_zero]
    have h02 : ⟪-F.N 0, x 2 - x 1⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 0 (x 2) (x 1), F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self, neg_zero]
    rw [hv, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h00, h02, mul_zero, mul_zero, zero_add, zero_add]
  have hwK_sub : hs_wK x = Fibre236.h236 x 0 • ((x 4 - x 1) - (x 6 - x 1)) -
      Fibre236.h236 x 4 • ((x 0 - x 1) - (x 6 - x 1)) := by
    rw [hs_wK_eq]; abel_nf
  rw [hwK_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right _ (x 4 - x 1) (x 6 - x 1), inner_sub_right _ (x 0 - x 1) (x 6 - x 1),
    hN0_eq 4, hN0_eq 6, hN0_eq 0,
    (Fibre236.oblX_basis T.det_ne).2.1.2.2, (Fibre236.oblX_basis T.det_ne).2.2.2.2.2]
  have hh0 : Fibre236.h236 x 0 = 1 + omega3 x := (Fibre236.h236_vals T).2.1
  have hh4 : Fibre236.h236 x 4 = 1 + omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 := rfl
  have ha4 : oblX0 x 4 = 1 + omega4 x * oblX2 x 4 - oblX6 x 4 := by
    have : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by rw [omega4, div_mul_cancel₀ _ hb4.ne']
    linarith
  have halg : Fibre236.h236 x 0 * (oblX6 x 4 * (1 * ⟪-F.N 0, x 6 - x 1⟫) - 1 * ⟪-F.N 0, x 6 - x 1⟫) -
      Fibre236.h236 x 4 * (0 * ⟪-F.N 0, x 6 - x 1⟫ - 1 * ⟪-F.N 0, x 6 - x 1⟫) =
      (omega3 x * omega4 x - 1) * oblX2 x 4 * ⟪-F.N 0, x 6 - x 1⟫ := by
    rw [hh0, hh4, ha4]; ring
  rw [halg]
  exact mul_pos (mul_pos (sub_pos.mpr hw34) hb4) hk0

private lemma hs_N5_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪-F.N 5, hs_wK x⟫ := by
  let T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hk5 : 0 < ⟪-F.N 5, x 0 - x 1⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 5 (x 0) (x 1), F.zero 5 1 (by decide), sub_zero]
    exact F.neg 5 0 (by decide)
  have hN5_eq : ∀ v : Fin 7, ⟪-F.N 5, x v - x 1⟫ = oblX0 x v * ⟪-F.N 5, x 0 - x 1⟫ := by
    intro v
    have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
        oblX6 x v • (x 6 - x 1) := by rw [T.rep v]; abel
    have h52 : ⟪-F.N 5, x 2 - x 1⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 5 (x 2) (x 1), F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self, neg_zero]
    have h56 : ⟪-F.N 5, x 6 - x 1⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 5 (x 6) (x 1), F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self, neg_zero]
    rw [hv, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h52, h56, mul_zero, mul_zero, add_zero, add_zero]
  have hwK_sub : hs_wK x = Fibre236.h236 x 0 • ((x 4 - x 1) - (x 6 - x 1)) -
      Fibre236.h236 x 4 • ((x 0 - x 1) - (x 6 - x 1)) := by
    rw [hs_wK_eq]; abel_nf
  rw [hwK_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right _ (x 4 - x 1) (x 6 - x 1), inner_sub_right _ (x 0 - x 1) (x 6 - x 1),
    hN5_eq 4, hN5_eq 6, hN5_eq 0,
    (Fibre236.oblX_basis T.det_ne).2.1.1, (Fibre236.oblX_basis T.det_ne).2.2.2.1]
  have hh0 : Fibre236.h236 x 0 = 1 + omega3 x := (Fibre236.h236_vals T).2.1
  have hh4 : Fibre236.h236 x 4 = 1 + omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 := rfl
  have ha4 : oblX0 x 4 = 1 + omega4 x * oblX2 x 4 - oblX6 x 4 := by
    have : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by rw [omega4, div_mul_cancel₀ _ hb4.ne']
    linarith
  have halg : Fibre236.h236 x 0 * (oblX0 x 4 * (1 * ⟪-F.N 5, x 0 - x 1⟫) - 0 * (1 * ⟪-F.N 5, x 0 - x 1⟫)) -
      Fibre236.h236 x 4 * (1 * ⟪-F.N 5, x 0 - x 1⟫ - 0 * (1 * ⟪-F.N 5, x 0 - x 1⟫)) =
      (omega4 x + 1) * oblX2 x 4 * ⟪-F.N 5, x 0 - x 1⟫ := by
    rw [hh0, hh4, ha4]; ring
  rw [halg]
  exact mul_pos (mul_pos (by linarith [hC.2.1]) hb4) hk5

private lemma hs_N2_wK_nonneg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 ≤ ⟪-F.N 2, hs_wK x⟫ := by
  let T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hk2 : 0 < ⟪-F.N 2, x 1 - x 0⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 2 (x 1) (x 0), F.zero 2 0 (by decide), sub_zero]
    exact F.neg 2 1 (by decide)
  have h20 : ⟪-F.N 2, x 0 - x 1⟫ = -⟪-F.N 2, x 1 - x 0⟫ := by
    rw [show x 0 - x 1 = -(x 1 - x 0) by abel, inner_neg_right]
  have h22 : ⟪-F.N 2, x 2 - x 1⟫ = -⟪-F.N 2, x 1 - x 0⟫ := by
    have h202 : ⟪-F.N 2, x 2 - x 0⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 2 (x 2) (x 0), F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    have heq : x 2 - x 1 = (x 2 - x 0) - (x 1 - x 0) := by abel
    rw [heq, inner_sub_right, h202, zero_sub]
  have h26 : ⟪-F.N 2, x 6 - x 1⟫ = omega5 x * ⟪-F.N 2, x 1 - x 0⟫ := by
    have h250 : ⟪-F.N 2, x 5 - x 0⟫ = 0 := by
      rw [inner_neg_left, ← F.hN 2 (x 5) (x 0), F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self, neg_zero]
    have h50 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by
      have := T.rep 5
      calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
        _ = _ := by rw [this]; module
    rw [h50, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h20, h22] at h250
    have hw5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
      rw [omega5, div_mul_cancel₀ _ hc5.ne']
    have heq : oblX6 x 5 * ⟪-F.N 2, x 6 - x 1⟫ = oblX6 x 5 * (omega5 x * ⟪-F.N 2, x 1 - x 0⟫) := by
      linear_combination h250 + ⟪-F.N 2, x 1 - x 0⟫ * hw5
    exact mul_left_cancel₀ hc5.ne' heq
  have hN2_eq : ∀ v : Fin 7, ⟪-F.N 2, x v - x 1⟫ =
      (omega5 x * oblX6 x v - oblX0 x v - oblX2 x v) * ⟪-F.N 2, x 1 - x 0⟫ := by
    intro v
    have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
        oblX6 x v • (x 6 - x 1) := by rw [T.rep v]; abel
    rw [hv, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h20, h22, h26]
    ring
  have hwK_sub : hs_wK x = Fibre236.h236 x 0 • ((x 4 - x 1) - (x 6 - x 1)) -
      Fibre236.h236 x 4 • ((x 0 - x 1) - (x 6 - x 1)) := by
    rw [hs_wK_eq]; abel_nf
  rw [hwK_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right _ (x 4 - x 1) (x 6 - x 1), inner_sub_right _ (x 0 - x 1) (x 6 - x 1),
    hN2_eq 4, hN2_eq 6, hN2_eq 0,
    (Fibre236.oblX_basis T.det_ne).2.1.1, (Fibre236.oblX_basis T.det_ne).2.1.2.1,
    (Fibre236.oblX_basis T.det_ne).2.1.2.2, (Fibre236.oblX_basis T.det_ne).2.2.2.1,
    (Fibre236.oblX_basis T.det_ne).2.2.2.2.1, (Fibre236.oblX_basis T.det_ne).2.2.2.2.2]
  have hh0 : Fibre236.h236 x 0 = 1 + omega3 x := (Fibre236.h236_vals T).2.1
  have hh4 : Fibre236.h236 x 4 = 1 + omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 := rfl
  have ha4 : oblX0 x 4 = 1 + omega4 x * oblX2 x 4 - oblX6 x 4 := by
    have : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by rw [omega4, div_mul_cancel₀ _ hb4.ne']
    linarith
  have hdel : Delta24 x = omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2 := rfl
  have halg : Fibre236.h236 x 0 * ((omega5 x * oblX6 x 4 - oblX0 x 4 - oblX2 x 4) * ⟪-F.N 2, x 1 - x 0⟫ -
        (omega5 x * 1 - 0 - 0) * ⟪-F.N 2, x 1 - x 0⟫) -
      Fibre236.h236 x 4 * ((omega5 x * 0 - 1 - 0) * ⟪-F.N 2, x 1 - x 0⟫ -
        (omega5 x * 1 - 0 - 0) * ⟪-F.N 2, x 1 - x 0⟫) =
      Delta24 x * oblX2 x 4 * ⟪-F.N 2, x 1 - x 0⟫ := by
    rw [hh0, hh4, hdel, ha4]; ring
  rw [halg]
  exact mul_nonneg (mul_nonneg hC.2.2.2 hb4.le) hk2.le

private lemma hs_N7_eq_smul_eta (F : S0xFac 9 s0x_S24 x) (_hC : CbarIn x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ∃ c : ℝ, 0 < c ∧ F.N 7 = c • Fibre236.eta236Vec x := by
  let T := M4.type24OfFac F
  have hne : cross (x 3 - x 2) (x 6 - x 2) ≠ 0 := hs_cross_236_ne_zero F h4
  have hN7_cr : cross (F.N 7) (cross (x 3 - x 2) (x 6 - x 2)) = 0 := by
    have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
    rw [hs_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
  have heta_cr : cross (Fibre236.eta236Vec x) (cross (x 3 - x 2) (x 6 - x 2)) = 0 := by
    have he3 : Fibre236.eta236 x (x 3 - x 2) = 0 := by
      rw [Fibre236.eta236_diff T 3 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.2, sub_self]
    have he6 : Fibre236.eta236 x (x 6 - x 2) = 0 := by
      rw [Fibre236.eta236_diff T 6 2, (Fibre236.h236_vals T).2.2.1, (Fibre236.h236_vals T).2.2.2.1, sub_self]
    rw [hs_cross_cross_eq]
    have h1 : ⟪Fibre236.eta236Vec x, x 3 - x 2⟫ = 0 := he3
    have h2 : ⟪Fibre236.eta236Vec x, x 6 - x 2⟫ = 0 := he6
    rw [h1, h2, zero_smul, zero_smul, sub_self]
  set c236 := cross (x 3 - x 2) (x 6 - x 2)
  have hsmN := hs_cross_eq_zero_smul c236 (F.N 7) c236 hN7_cr
  have hsmE := hs_cross_eq_zero_smul c236 (Fibre236.eta236Vec x) c236 heta_cr
  have hc_pos : ⟪c236, c236⟫ ≠ 0 := (real_inner_self_pos.mpr hne).ne'
  have hEc_ne : ⟪c236, Fibre236.eta236Vec x⟫ ≠ 0 := by
    intro h0
    have hE0 : ⟪c236, c236⟫ • Fibre236.eta236Vec x = 0 := by rw [← hsmE, h0, zero_smul]
    have hEv : Fibre236.eta236Vec x = 0 := (smul_eq_zero.mp hE0).resolve_left hc_pos
    exact Fibre236.eta236Vec_ne_zero T.det_ne hEv
  set c := ⟪c236, F.N 7⟫ / ⟪c236, Fibre236.eta236Vec x⟫
  have hN_eq : F.N 7 = c • Fibre236.eta236Vec x := by
    apply smul_right_injective ℝ³ hc_pos
    calc ⟪c236, c236⟫ • F.N 7 = ⟪c236, F.N 7⟫ • c236 := hsmN.symm
      _ = c • (⟪c236, Fibre236.eta236Vec x⟫ • c236) := by
          dsimp [c]; rw [smul_smul, div_mul_cancel₀ _ hEc_ne]
      _ = c • (⟪c236, c236⟫ • Fibre236.eta236Vec x) := by rw [hsmE]
      _ = ⟪c236, c236⟫ • (c • Fibre236.eta236Vec x) := smul_comm _ _ _
  have hc_pos' : 0 < c := by
    have h71 : ⟪F.N 7, x 1 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 1) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 1 (by decide)
    have he12 : Fibre236.eta236 x (x 1 - x 2) = -1 := by
      rw [Fibre236.eta236_diff T 1 2, (Fibre236.h236_vals T).1, (Fibre236.h236_vals T).2.2.1, zero_sub]
    rw [hN_eq, real_inner_smul_left] at h71
    change c * Fibre236.eta236 x (x 1 - x 2) < 0 at h71
    rw [he12, mul_neg_one, neg_lt_zero] at h71
    exact h71
  exact ⟨c, hc_pos', hN_eq⟩

private lemma hs_h236_4_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    0 < Fibre236.h236 x 4 := by
  let T := M4.type24OfFac F
  obtain ⟨c, hc0, hN_eq⟩ := hs_N7_eq_smul_eta F hC h4
  have h74 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
    rw [← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 4 (by decide)
  rw [hN_eq, real_inner_smul_left] at h74
  change c * Fibre236.eta236 x (x 4 - x 6) < 0 at h74
  rw [Fibre236.eta236_diff T 4 6, (Fibre236.h236_vals T).2.2.2.1, zero_sub, mul_neg, neg_lt_zero] at h74
  exact (mul_pos_iff_of_pos_left hc0).mp h74

private lemma hs_N2_wK_pos_of_h4_lt_h0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hh : Fibre236.h236 x 4 < Fibre236.h236 x 0) :
    0 < ⟪-F.N 2, hs_wK x⟫ := by
  refine lt_of_le_of_ne (hs_N2_wK_nonneg F hC) (fun heq => ?_)
  let T := M4.type24OfFac F
  have hh0 : 0 < Fibre236.h236 x 0 := by rw [(Fibre236.h236_vals T).2.1]; linarith [hC.1]
  have hh4 : 0 < Fibre236.h236 x 4 := hs_h236_4_pos F hC h4
  set lK := (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0
  have hlK0 : 0 < lK := div_pos (sub_pos.mpr hh) hh0
  have hlK1 : lK < 1 := by
    rw [div_lt_one hh0]; linarith
  have hwK_lK : hs_wK x = Fibre236.h236 x 0 • ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) := by
    dsimp [hs_wK, lK]
    have h0ne : Fibre236.h236 x 0 ≠ 0 := hh0.ne'
    calc Fibre236.h236 x 4 • (x 4 - x 0) + (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6)
        = (Fibre236.h236 x 0 * (1 - (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 0) +
          (Fibre236.h236 x 0 * ((Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 6) := by
          congr 1
          · congr 1; field_simp [h0ne]; ring
          · congr 1; field_simp [h0ne]
      _ = Fibre236.h236 x 0 • ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) := by
          dsimp [lK]; rw [smul_add, smul_smul, smul_smul]
  have h2_E0 : 0 < ⟪-F.N 2, x 4 - x 0⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 2 (x 4) (x 0), F.zero 2 0 (by decide), sub_zero]
    exact F.neg 2 4 (by decide)
  have h7_E1 : 0 < ⟪-F.N 7, x 4 - x 6⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 4 (by decide)
  have h2_lK : ⟪-F.N 2, (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ = 0 := by
    rw [hwK_lK, real_inner_smul_right] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hh0.ne'
  have h7_lK : ⟪-F.N 7, (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ = 0 := by
    have h70 := hs_N7_wK_zero F h4
    rw [hwK_lK, real_inner_smul_right] at h70
    rw [inner_neg_left, neg_eq_zero]
    exact (mul_eq_zero.mp h70).resolve_left hh0.ne'
  obtain ⟨l0, hl0, hl1, hfac0⟩ := hs_t4_fac_pos F h4
  have h2_pos : 0 < ⟪-F.N 2, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ := hfac0 1
  have h7_pos : 0 < ⟪-F.N 7, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ := hfac0 4
  have h2_diff : ⟪-F.N 2, (x 4 - x 6) - (x 4 - x 0)⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h2_lK
    rw [inner_sub_right]
    nlinarith
  have h7_diff : 0 < ⟪-F.N 7, (x 4 - x 6) - (x 4 - x 0)⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h7_lK
    rw [inner_sub_right]
    nlinarith
  have h2_exp : ⟪-F.N 2, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ =
      (l0 - lK) * ⟪-F.N 2, (x 4 - x 6) - (x 4 - x 0)⟫ := by
    have h1 : (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6) =
        ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) + (l0 - lK) • ((x 4 - x 6) - (x 4 - x 0)) := by module
    rw [h1, inner_add_right, real_inner_smul_right, h2_lK, zero_add]
  have h7_exp : ⟪-F.N 7, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ =
      (l0 - lK) * ⟪-F.N 7, (x 4 - x 6) - (x 4 - x 0)⟫ := by
    have h1 : (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6) =
        ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) + (l0 - lK) • ((x 4 - x 6) - (x 4 - x 0)) := by module
    rw [h1, inner_add_right, real_inner_smul_right, h7_lK, zero_add]
  rw [h2_exp] at h2_pos
  rw [h7_exp] at h7_pos
  have hl_lt : l0 < lK := by nlinarith
  have hl_gt : lK < l0 := by nlinarith
  linarith

private lemma hs_not_wallE_t4_of_wK_germ (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hh : Fibre236.h236 x 4 < Fibre236.h236 x 0)
    (hN6 : 0 < ⟪-F.N 6, hs_wK x⟫)
    (u : ℝ³) (hu : 0 < ⟪u, hs_wK x⟫)
    (h63_nz : ¬ (⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0))
    (h35_nz : ¬ (⟪x 3 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 4 - x 6⟫ = 0))
    (h50_nz : ¬ (⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0))
    (hnc : ∀ l : ℝ, 0 < l → l < 1 →
      (∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫) →
      0 < ⟪u, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ →
      ¬ (max ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
              ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ ≤
          min ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
              ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫)) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  let T := M4.type24OfFac F
  have hh0 : 0 < Fibre236.h236 x 0 := by rw [(Fibre236.h236_vals T).2.1]; linarith [hC.1]
  have hh4 : 0 < Fibre236.h236 x 4 := hs_h236_4_pos F hC h4
  set lK := (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0
  have hlK0 : 0 < lK := div_pos (sub_pos.mpr hh) hh0
  have hlK1 : lK < 1 := by rw [div_lt_one hh0]; linarith
  have hwK_lK : hs_wK x = Fibre236.h236 x 0 • ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) := by
    dsimp [hs_wK, lK]
    have h0ne : Fibre236.h236 x 0 ≠ 0 := hh0.ne'
    calc Fibre236.h236 x 4 • (x 4 - x 0) + (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6)
        = (Fibre236.h236 x 0 * (1 - (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 0) +
          (Fibre236.h236 x 0 * ((Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 6) := by
          congr 1
          · congr 1; field_simp [h0ne]; ring
          · congr 1; field_simp [h0ne]
      _ = Fibre236.h236 x 0 • ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) := by
          dsimp [lK]; rw [smul_add, smul_smul, smul_smul]
  have hfac_lK : ∀ i : Fin 4, 0 < ⟪![-F.N 0, -F.N 2, -F.N 5, -F.N 6] i,
      (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ := by
    have hpos : ∀ v : ℝ³, 0 < ⟪v, hs_wK x⟫ →
        0 < ⟪v, (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ := by
      intro v hv; rw [hwK_lK, real_inner_smul_right] at hv
      exact (mul_pos_iff_of_pos_left hh0).mp hv
    intro i; fin_cases i
    · exact hpos _ (hs_N0_wK_pos F hC)
    · exact hpos _ (hs_N2_wK_pos_of_h4_lt_h0 F hC h4 hh)
    · exact hpos _ (hs_N5_wK_pos F hC)
    · exact hpos _ hN6
  have hu_lK : 0 < ⟪u, (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ := by
    rw [hwK_lK, real_inner_smul_right] at hu
    exact (mul_pos_iff_of_pos_left hh0).mp hu
  have h7_E1 : 0 < ⟪-F.N 7, x 4 - x 6⟫ := by
    rw [inner_neg_left, neg_pos, ← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 4 (by decide)
  have h7_lK : ⟪-F.N 7, (1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)⟫ = 0 := by
    have h70 := hs_N7_wK_zero F h4
    rw [hwK_lK, real_inner_smul_right] at h70
    rw [inner_neg_left, neg_eq_zero]
    exact (mul_eq_zero.mp h70).resolve_left hh0.ne'
  have h7_diff : 0 < ⟪-F.N 7, (x 4 - x 6) - (x 4 - x 0)⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h7_lK
    rw [inner_sub_right]; nlinarith
  -- Step slightly above lK to make all 5 fac forms and u strictly positive
  set E0 := x 4 - x 0
  set E1 := x 4 - x 6
  set wK0 := (1 - lK) • E0 + lK • E1
  have hstep : ∀ v : ℝ³, 0 < ⟪v, wK0⟫ → ∃ e > 0, ∀ t : ℝ, 0 < t → t < e →
      0 < ⟪v, (1 - (lK + t)) • E0 + (lK + t) • E1⟫ := by
    intro v hv
    refine ⟨⟪v, wK0⟫ / (2 * (|⟪v, E1 - E0⟫| + 1)), div_pos hv (by positivity), fun t ht0 hte => ?_⟩
    have hdiff : (1 - (lK + t)) • E0 + (lK + t) • E1 = wK0 + t • (E1 - E0) := by
      dsimp [wK0]; module
    rw [hdiff, inner_add_right, real_inner_smul_right]
    have hbd : |t * ⟪v, E1 - E0⟫| ≤ ⟪v, wK0⟫ / 2 := by
      rw [abs_mul, abs_of_pos ht0]
      calc t * |⟪v, E1 - E0⟫|
          ≤ (⟪v, wK0⟫ / (2 * (|⟪v, E1 - E0⟫| + 1))) * (|⟪v, E1 - E0⟫| + 1) := by
            refine mul_le_mul hte.le (by linarith [abs_nonneg ⟪v, E1 - E0⟫]) (abs_nonneg _) (by positivity)
        _ = ⟪v, wK0⟫ / 2 := by field_simp
    linarith [neg_abs_le (t * ⟪v, E1 - E0⟫)]
  choose ef hef_pos hef using fun i : Fin 4 => hstep _ (hfac_lK i)
  obtain ⟨eu, heu_pos, heu⟩ := hstep u hu_lK
  set t0 := min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) / 2
  have ht0_pos : 0 < t0 := by
    dsimp [t0]
    have h1 : 0 < min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) := by
      simp only [lt_min_iff, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
      exact ⟨sub_pos.mpr hlK1, heu_pos, hef_pos⟩
    linarith
  have hl_lt1 : lK + t0 < 1 := by
    have : t0 ≤ (1 - lK) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hfac_t0 : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i,
      (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ := by
    intro i
    fin_cases i
    · exact hef 0 t0 ht0_pos (by
        have hle : min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) ≤ ef 0 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le ef (Finset.mem_univ (0 : Fin 4))))
        have hle2 : t0 ≤ ef 0 / 2 := by dsimp [t0]; exact div_le_div_of_nonneg_right hle (by norm_num)
        linarith [hef_pos 0])
    · exact hef 1 t0 ht0_pos (by
        have hle : min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) ≤ ef 1 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le ef (Finset.mem_univ (1 : Fin 4))))
        have hle2 : t0 ≤ ef 1 / 2 := by dsimp [t0]; exact div_le_div_of_nonneg_right hle (by norm_num)
        linarith [hef_pos 1])
    · exact hef 2 t0 ht0_pos (by
        have hle : min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) ≤ ef 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le ef (Finset.mem_univ (2 : Fin 4))))
        have hle2 : t0 ≤ ef 2 / 2 := by dsimp [t0]; exact div_le_div_of_nonneg_right hle (by norm_num)
        linarith [hef_pos 2])
    · exact hef 3 t0 ht0_pos (by
        have hle : min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) ≤ ef 3 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le ef (Finset.mem_univ (3 : Fin 4))))
        have hle2 : t0 ≤ ef 3 / 2 := by dsimp [t0]; exact div_le_div_of_nonneg_right hle (by norm_num)
        linarith [hef_pos 3])
    · have hdiff : (1 - (lK + t0)) • E0 + (lK + t0) • E1 = wK0 + t0 • (E1 - E0) := by
        dsimp [wK0]; module
      change 0 < ⟪-F.N 7, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫
      rw [hdiff, inner_add_right, real_inner_smul_right, h7_lK, zero_add]
      exact mul_pos ht0_pos h7_diff
  have hu_t0 : 0 < ⟪u, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ :=
    heu t0 ht0_pos (by
      have hle : min (1 - lK) (min eu (Finset.univ.inf' Finset.univ_nonempty ef)) ≤ eu :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hle2 : t0 ≤ eu / 2 := by dsimp [t0]; exact div_le_div_of_nonneg_right hle (by norm_num)
      linarith [heu_pos])
  let vs : Fin 4 → ℝ³ := ![x 0 - x 6, x 6 - x 3, x 3 - x 5, x 5 - x 0]
  have hvs : ∀ k : Fin 4, ⟪vs k, E0⟫ ≠ ⟪vs k, E1⟫ ∨
      ⟪vs k, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ ≠ 0 := by
    intro k
    fin_cases k <;> dsimp [vs]
    · left; intro heq
      have h06_ne : x 0 - x 6 ≠ 0 :=
        sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (0 : Fin 7) ≠ 6))
      have hdiff : ⟪x 0 - x 6, E0 - E1⟫ = 0 := by rw [inner_sub_right, heq, sub_self]
      have h60 : E0 - E1 = -(x 0 - x 6) := by dsimp [E0, E1]; abel
      rw [h60, inner_neg_right, neg_eq_zero] at hdiff
      exact (real_inner_self_pos.mpr h06_ne).ne' hdiff
    · by_cases hnz : ⟪x 6 - x 3, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ = 0
      · left; intro heq; apply h63_nz
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq] at hnz
        have h1 : ⟪x 6 - x 3, E1⟫ = 0 := by linarith
        exact ⟨heq.trans h1, h1⟩
      · exact Or.inr hnz
    · by_cases hnz : ⟪x 3 - x 5, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ = 0
      · left; intro heq; apply h35_nz
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq] at hnz
        have h1 : ⟪x 3 - x 5, E1⟫ = 0 := by linarith
        exact ⟨heq.trans h1, h1⟩
      · exact Or.inr hnz
    · by_cases hnz : ⟪x 5 - x 0, (1 - (lK + t0)) • E0 + (lK + t0) • E1⟫ = 0
      · left; intro heq; apply h50_nz
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq] at hnz
        have h1 : ⟪x 5 - x 0, E1⟫ = 0 := by linarith
        exact ⟨heq.trans h1, h1⟩
      · exact Or.inr hnz
  obtain ⟨l1, hl1_0, hl1_1, hfac1, hu1, hne1⟩ :=
    hs_perturb_off_ties_with F (lt_trans hlK0 (lt_add_of_pos_right lK ht0_pos)) hl_lt1 hfac_t0 u hu_t0 vs hvs
  have h06' : ⟪x 0, (1 - l1) • E0 + l1 • E1⟫ ≠ ⟪x 6, (1 - l1) • E0 + l1 • E1⟫ := by
    intro heq; exact hne1 0 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
  have h63' : ⟪x 6, (1 - l1) • E0 + l1 • E1⟫ ≠ ⟪x 3, (1 - l1) • E0 + l1 • E1⟫ := by
    intro heq; exact hne1 1 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
  have h35' : ⟪x 3, (1 - l1) • E0 + l1 • E1⟫ ≠ ⟪x 5, (1 - l1) • E0 + l1 • E1⟫ := by
    intro heq; exact hne1 2 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
  have h50' : ⟪x 5, (1 - l1) • E0 + l1 • E1⟫ ≠ ⟪x 0, (1 - l1) • E0 + l1 • E1⟫ := by
    intro heq; exact hne1 3 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
  exact not_wallE_0536_t4_of_non_crown F hl1_0 hl1_1 (Or.inl rfl)
    (fun i => Or.inl (hfac1 i)) h06' h63' h35' h50' (hnc l1 hl1_0 hl1_1 hfac1 hu1)
    (hs_not_crown65 F hl1_0 hl1_1 hfac1 h06' h63' h35' h50')

private lemma hs_h35_nz_06 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h06 : ⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫) :
    ¬ (⟪x 3 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 4 - x 6⟫ = 0) := by
  rintro ⟨h0, h1⟩
  obtain ⟨c, hc0, hc⟩ := hs_persistTie_06_smul F h4 h06
  have h06' : ⟪x 3 - x 5, x 0 - x 6⟫ = 0 := by
    have hs : x 0 - x 6 = (x 4 - x 6) - (x 4 - x 0) := by abel
    rw [hs, inner_sub_right, h1, h0, sub_self]
  rw [hc, real_inner_smul_right] at h06'
  have h7_35 : ⟪x 3 - x 5, F.N 7⟫ ≠ 0 := by
    rw [real_inner_comm, ← F.hN 7 (x 3) (x 5), F.zero 7 3 (by decide), zero_sub, neg_ne_zero]
    exact (F.neg 7 5 (by decide)).ne
  exact h7_35 ((mul_eq_zero.mp h06').resolve_left hc0.ne)

private lemma hs_vol3_cyc (a b c : ℝ³) : vol3 a b c = ⟪cross a b, c⟫ := by
  simp [vol3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

private lemma hs_vol3_swap (a b c : ℝ³) : vol3 a b c = -vol3 a c b := by
  simp only [vol3]; ring

private lemma hs_cross_smul_left (c : ℝ) (a b : ℝ³) : cross (c • a) b = c • cross a b := by
  ext i; fin_cases i <;> simp [cross, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma hs_cross_smul_right (c : ℝ) (a b : ℝ³) : cross a (c • b) = c • cross a b := by
  ext i; fin_cases i <;> simp [cross, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma hs_N6_wK_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (_hh : Fibre236.h236 x 4 < Fibre236.h236 x 0)
    (h46 : 0 < ⟪hs_wK x, x 4 - x 6⟫) :
    0 < ⟪-F.N 6, hs_wK x⟫ := by
  let T := M4.type24OfFac F
  have hh4 : 0 < Fibre236.h236 x 4 := hs_h236_4_pos F hC h4
  have hN4_orth : ⟪F.N 4, hs_wK x⟫ = 0 := by
    have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    have h46z : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
    dsimp [hs_wK]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h40, h46z, mul_zero,
      mul_zero, add_zero]
  set w47 := cross (F.N 4) (F.N 7)
  have hw47_ne : w47 ≠ 0 := by
    intro hz
    have hsm := hs_cross_eq_zero_smul (F.N 7) (F.N 4) (F.N 7) hz
    have h7_ne : F.N 7 ≠ 0 := by
      intro h0
      have h70 : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
        rw [← F.hN 7 (x 0) (x 6), F.zero 7 6 (by decide), sub_zero]
        exact F.neg 7 0 (by decide)
      rw [h0, inner_zero_left] at h70
      exact lt_irrefl 0 h70
    have h77 : ⟪F.N 7, F.N 7⟫ ≠ 0 := (real_inner_self_pos.mpr h7_ne).ne'
    have hN4_7 : F.N 4 = (⟪F.N 7, F.N 4⟫ / ⟪F.N 7, F.N 7⟫) • F.N 7 := by
      apply smul_right_injective ℝ³ h77
      calc ⟪F.N 7, F.N 7⟫ • F.N 4 = ⟪F.N 7, F.N 4⟫ • F.N 7 := hsm.symm
        _ = ⟪F.N 7, F.N 7⟫ • ((⟪F.N 7, F.N 4⟫ / ⟪F.N 7, F.N 7⟫) • F.N 7) := by
            rw [smul_smul, mul_div_cancel₀ _ h77]
    have h7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h4_32 : ⟪F.N 4, x 3 - x 2⟫ = 0 := by
      rw [hN4_7, real_inner_smul_left, h7_32, mul_zero]
    exact h4.ne h4_32
  have hw47_self : ⟪w47, w47⟫ ≠ 0 := (real_inner_self_pos.mpr hw47_ne).ne'
  set s := ⟪w47, hs_wK x⟫ / ⟪w47, w47⟫
  have hwK_eq : hs_wK x = s • w47 := by
    have h7wK : ⟪hs_wK x, F.N 7⟫ = 0 := by rw [real_inner_comm]; exact hs_N7_wK_zero F h4
    have h4wK : ⟪hs_wK x, F.N 4⟫ = 0 := by rw [real_inner_comm]; exact hN4_orth
    have hcr : cross (hs_wK x) w47 = 0 := by
      dsimp [w47]
      rw [hs_cross_cross_eq, h7wK, h4wK, zero_smul, zero_smul, sub_self]
    have hsm := hs_cross_eq_zero_smul w47 (hs_wK x) w47 hcr
    apply smul_right_injective ℝ³ hw47_self
    calc ⟪w47, w47⟫ • hs_wK x = ⟪w47, hs_wK x⟫ • w47 := hsm.symm
      _ = ⟪w47, w47⟫ • (s • w47) := by dsimp [s]; rw [smul_smul, mul_div_cancel₀ _ hw47_self]
  set c406 := cross (x 4 - x 0) (x 4 - x 6)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hvol406 : vol3 (x 4 - x 0) (x 4 - x 6) (x 2 - x 0) =
      (1 + omega4 x) * oblX2 x 4 * det24 x := by
    have h40_rep : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) := by rw [T.rep 4]; module
    have h46_rep : x 4 - x 6 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        (oblX6 x 4 - 1) • (x 6 - x 1) := by rw [T.rep 4]; module
    have h20_rep : x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
        (0 : ℝ) • (x 6 - x 1) := by module
    have hdet : vol3 (x 4 - x 0) (x 4 - x 6) (x 2 - x 0) =
        (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * det24 x := by
      rw [h40_rep, h46_rep, h20_rep]
      simp only [vol3, det24, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hw4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
      rw [omega4, div_mul_cancel₀ _ hb4.ne']
    rw [hdet]
    linear_combination det24 x * hw4
  have hc406_ne : c406 ≠ 0 := by
    intro hz
    have hv0 : vol3 (x 4 - x 0) (x 4 - x 6) (x 2 - x 0) = 0 := by
      rw [hs_vol3_cyc]; change ⟪c406, x 2 - x 0⟫ = 0; rw [hz, inner_zero_left]
    rw [hvol406] at hv0
    have hpos : 0 < (1 + omega4 x) * oblX2 x 4 := mul_pos (by linarith [hC.2.1]) hb4
    have hpos_ne : (1 + omega4 x) * oblX2 x 4 ≠ 0 := by linarith
    exact T.det_ne ((mul_eq_zero.mp hv0).resolve_left hpos_ne)
  have hc406_self : ⟪c406, c406⟫ ≠ 0 := (real_inner_self_pos.mpr hc406_ne).ne'
  set k4 := ⟪c406, F.N 4⟫ / ⟪c406, c406⟫
  have hN4_eq : F.N 4 = k4 • c406 := by
    have hcr : cross (F.N 4) c406 = 0 := by
      have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
        rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
      have h46z : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
        rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
      dsimp [c406]
      rw [hs_cross_cross_eq, h46z, h40, zero_smul, zero_smul, sub_self]
    have hsm := hs_cross_eq_zero_smul c406 (F.N 4) c406 hcr
    apply smul_right_injective ℝ³ hc406_self
    calc ⟪c406, c406⟫ • F.N 4 = ⟪c406, F.N 4⟫ • c406 := hsm.symm
      _ = ⟪c406, c406⟫ • (k4 • c406) := by dsimp [k4]; rw [smul_smul, mul_div_cancel₀ _ hc406_self]
  have hk4_det : k4 * det24 x < 0 := by
    have h420 : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
      rw [← F.hN 4 (x 2) (x 0), F.zero 4 0 (by decide), sub_zero]
      exact F.neg 4 2 (by decide)
    rw [hN4_eq, real_inner_smul_left, ← hs_vol3_cyc, hvol406] at h420
    have hpos : 0 < (1 + omega4 x) * oblX2 x 4 := mul_pos (by linarith [hC.2.1]) hb4
    have h1 : (k4 * det24 x) * ((1 + omega4 x) * oblX2 x 4) < 0 := by linarith
    exact (mul_neg_iff.mp h1).elim (fun ⟨_, h⟩ => absurd h (not_lt_of_gt hpos)) (fun ⟨h, _⟩ => h)
  have h746 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
    rw [← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 4 (by decide)
  have hw47_46 : Fibre236.h236 x 4 * ⟪w47, x 4 - x 6⟫ =
      -k4 * ⟪F.N 7, x 4 - x 6⟫ * ⟪hs_wK x, x 4 - x 6⟫ := by
    have hcyc : ⟪w47, x 4 - x 6⟫ = ⟪F.N 7, cross (x 4 - x 6) (F.N 4)⟫ := by
      dsimp [w47]
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have hcr4 : cross (x 4 - x 6) (F.N 4) =
        k4 • (⟪x 4 - x 6, x 4 - x 6⟫ • (x 4 - x 0) - ⟪x 4 - x 6, x 4 - x 0⟫ • (x 4 - x 6)) := by
      rw [hN4_eq, hs_cross_smul_right]; dsimp [c406]; rw [hs_cross_cross_eq]
    rw [hcyc, hcr4, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right]
    have h7_wK : Fibre236.h236 x 4 * ⟪F.N 7, x 4 - x 0⟫ =
        -(Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪F.N 7, x 4 - x 6⟫ := by
      have h0 := hs_N7_wK_zero F h4
      dsimp [hs_wK] at h0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h0
      linarith
    have hwK_46 : ⟪hs_wK x, x 4 - x 6⟫ =
        Fibre236.h236 x 4 * ⟪x 4 - x 0, x 4 - x 6⟫ +
        (Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪x 4 - x 6, x 4 - x 6⟫ := by
      dsimp [hs_wK]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hcomm : ⟪x 4 - x 6, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 6⟫ := real_inner_comm _ _
    rw [hcomm]
    linear_combination k4 * ⟪x 4 - x 6, x 4 - x 6⟫ * h7_wK -
      (-k4 * ⟪F.N 7, x 4 - x 6⟫) * hwK_46
  have hs_k4 : 0 < s * k4 := by
    have h1 : s * (-k4 * ⟪F.N 7, x 4 - x 6⟫) * ⟪hs_wK x, x 4 - x 6⟫ =
        Fibre236.h236 x 4 * ⟪hs_wK x, x 4 - x 6⟫ := by
      have h2 : s * ⟪w47, x 4 - x 6⟫ = ⟪hs_wK x, x 4 - x 6⟫ := by
        rw [hwK_eq, real_inner_smul_left]
      linear_combination -s * hw47_46 + Fibre236.h236 x 4 * h2
    have h2 : s * (-k4 * ⟪F.N 7, x 4 - x 6⟫) = Fibre236.h236 x 4 :=
      mul_right_cancel₀ h46.ne' h1
    have h3 : (s * k4) * (-⟪F.N 7, x 4 - x 6⟫) = Fibre236.h236 x 4 := by linarith
    have hneg : 0 < -⟪F.N 7, x 4 - x 6⟫ := neg_pos.mpr h746
    nlinarith
  have hs_det : s * det24 x < 0 := by
    have hne0 : k4 ≠ 0 := by intro h; rw [h, zero_mul] at hk4_det; exact lt_irrefl 0 hk4_det
    have hk4_sq : 0 < k4 * k4 := mul_self_pos.mpr hne0
    have hmul : (s * det24 x) * (k4 * k4) = (s * k4) * (k4 * det24 x) := by ring
    have hneg : (s * k4) * (k4 * det24 x) < 0 := mul_neg_of_pos_of_neg hs_k4 hk4_det
    rw [← hmul] at hneg
    exact (mul_neg_iff.mp hneg).elim (fun ⟨_, h⟩ => absurd h (not_lt_of_gt hk4_sq)) (fun ⟨h, _⟩ => h)
  set c3262 := cross (x 3 - x 2) (x 6 - x 2)
  set c3252 := cross (x 3 - x 2) (x 5 - x 2)
  have hc3262_ne : c3262 ≠ 0 := hs_cross_236_ne_zero F h4
  have hc3262_self : ⟪c3262, c3262⟫ ≠ 0 := (real_inner_self_pos.mpr hc3262_ne).ne'
  set k7 := ⟪c3262, F.N 7⟫ / ⟪c3262, c3262⟫
  have hN7_eq : F.N 7 = k7 • c3262 := by
    have hcr : cross (F.N 7) c3262 = 0 := by
      have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
        rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
      have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
        rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
      dsimp [c3262]
      rw [hs_cross_cross_eq, h76, h73, zero_smul, zero_smul, sub_self]
    have hsm := hs_cross_eq_zero_smul c3262 (F.N 7) c3262 hcr
    apply smul_right_injective ℝ³ hc3262_self
    calc ⟪c3262, c3262⟫ • F.N 7 = ⟪c3262, F.N 7⟫ • c3262 := hsm.symm
      _ = ⟪c3262, c3262⟫ • (k7 • c3262) := by dsimp [k7]; rw [smul_smul, mul_div_cancel₀ _ hc3262_self]
  set D := vol3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2)
  have hk7_D : k7 * D < 0 := by
    have h75 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 5) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 5 (by decide)
    rw [hN7_eq, real_inner_smul_left, ← hs_vol3_cyc] at h75
    exact h75
  have hc3252_ne : c3252 ≠ 0 := by
    intro hz
    have hD0 : D = 0 := by
      dsimp [D]
      rw [hs_vol3_swap, hs_vol3_cyc]; change -⟪c3252, x 6 - x 2⟫ = 0; rw [hz, inner_zero_left, neg_zero]
    rw [hD0, mul_zero] at hk7_D
    exact lt_irrefl 0 hk7_D
  have hc3252_self : ⟪c3252, c3252⟫ ≠ 0 := (real_inner_self_pos.mpr hc3252_ne).ne'
  set k6 := ⟪c3252, F.N 6⟫ / ⟪c3252, c3252⟫
  have hN6_eq : F.N 6 = k6 • c3252 := by
    have hcr : cross (F.N 6) c3252 = 0 := by
      have h63 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
        rw [← F.hN 6 (x 3) (x 2), F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]
      have h65 : ⟪F.N 6, x 5 - x 2⟫ = 0 := by
        rw [← F.hN 6 (x 5) (x 2), F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_self]
      dsimp [c3252]
      rw [hs_cross_cross_eq, h65, h63, zero_smul, zero_smul, sub_self]
    have hsm := hs_cross_eq_zero_smul c3252 (F.N 6) c3252 hcr
    apply smul_right_injective ℝ³ hc3252_self
    calc ⟪c3252, c3252⟫ • F.N 6 = ⟪c3252, F.N 6⟫ • c3252 := hsm.symm
      _ = ⟪c3252, c3252⟫ • (k6 • c3252) := by dsimp [k6]; rw [smul_smul, mul_div_cancel₀ _ hc3252_self]
  have hk6_D : 0 < k6 * D := by
    have h66 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
      rw [← F.hN 6 (x 6) (x 2), F.zero 6 2 (by decide), sub_zero]
      exact F.neg 6 6 (by decide)
    rw [hN6_eq, real_inner_smul_left, ← hs_vol3_cyc, hs_vol3_swap] at h66
    linarith
  have hk7_det : k7 * det24 x < 0 := by
    have h71 : ⟪F.N 7, x 1 - x 2⟫ < 0 := by
      rw [← F.hN 7 (x 1) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 1 (by decide)
    have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hvol : vol3 (x 3 - x 2) (x 6 - x 2) (x 1 - x 2) = oblX0 x 3 * det24 x := by
      have h32_rep : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) +
          oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; module
      have h62_rep : x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) +
          (1 : ℝ) • (x 6 - x 1) := by module
      have h12_rep : x 1 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) +
          (0 : ℝ) • (x 6 - x 1) := by module
      rw [h32_rep, h62_rep, h12_rep]
      simp only [vol3, det24, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hN7_eq, real_inner_smul_left, ← hs_vol3_cyc, hvol] at h71
    have h1 : (k7 * det24 x) * oblX0 x 3 < 0 := by linarith
    exact (mul_neg_iff.mp h1).elim (fun ⟨_, h⟩ => absurd h (not_lt_of_gt ha3)) (fun ⟨h, _⟩ => h)
  have hk6_det : 0 < k6 * det24 x := by
    have hD0 : D ≠ 0 := by intro h; rw [h, mul_zero] at hk7_D; exact lt_irrefl 0 hk7_D
    have hk70 : k7 ≠ 0 := by intro h; rw [h, zero_mul] at hk7_D; exact lt_irrefl 0 hk7_D
    have hmul : (k6 * det24 x) * (k7 * D) * (k7 * D) =
        (k6 * D) * (k7 * det24 x) * (k7 * D) := by ring
    nlinarith [mul_self_pos.mpr (mul_ne_zero hk70 hD0)]
  have hs_k6 : s * k6 < 0 := by
    have hdet0 : det24 x ≠ 0 := T.det_ne
    have hmul : (s * k6) * (det24 x * det24 x) = (s * det24 x) * (k6 * det24 x) := by ring
    have hneg : (s * det24 x) * (k6 * det24 x) < 0 := mul_neg_of_neg_of_pos hs_det hk6_det
    rw [← hmul] at hneg
    exact (mul_neg_iff.mp hneg).elim (fun ⟨_, h⟩ => absurd h (not_lt_of_gt (mul_self_pos.mpr hdet0)))
      (fun ⟨h, _⟩ => h)
  have hcr76 : cross (F.N 7) (-F.N 6) = (-(k7 * D) * k6) • (x 3 - x 2) := by
    have hcr0 : cross c3262 c3252 = D • (x 3 - x 2) := by
      dsimp [c3262, c3252]
      rw [hs_cross_cross_eq]
      have h1 : ⟪c3262, x 5 - x 2⟫ = D := by rw [← hs_vol3_cyc]
      have h2 : ⟪c3262, x 3 - x 2⟫ = 0 := by
        dsimp [c3262]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      change ⟪c3262, x 5 - x 2⟫ • (x 3 - x 2) - ⟪c3262, x 3 - x 2⟫ • (x 5 - x 2) = D • (x 3 - x 2)
      rw [h1, h2, zero_smul, sub_zero]
    rw [hN7_eq, hN6_eq, ← neg_smul, hs_cross_smul_left, hs_cross_smul_right, hcr0, smul_smul, smul_smul]
    congr 1; ring
  have hfinal : ⟪-F.N 6, hs_wK x⟫ = (s * k6) * (-(k7 * D)) * ⟪F.N 4, x 3 - x 2⟫ := by
    rw [hwK_eq, real_inner_smul_right]
    have hcyc : ⟪-F.N 6, w47⟫ = ⟪F.N 4, cross (F.N 7) (-F.N 6)⟫ := by
      dsimp [w47]
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hcyc, hcr76, real_inner_smul_right]
    ring
  rw [hfinal]
  have hpos1 : 0 < -(k7 * D) := neg_pos.mpr hk7_D
  have hpos2 : 0 < (s * k6) * ⟪F.N 4, x 3 - x 2⟫ := mul_pos_of_neg_of_neg hs_k6 h4
  nlinarith

private lemma hs_sigma_tau_pos (F : S0xFac 9 s0x_S24 x) (hc34 : oblX6 x 3 < oblX6 x 4) :
    ∃ σ τ : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < τ ∧
      x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) := by
  obtain ⟨σ, τ, _, _, _, hσ, h30⟩ := hs_sigma_lt_one F hc34
  have h2_30 : ⟪F.N 2, x 3 - x 0⟫ < 0 := by
    rw [← F.hN 2 (x 3) (x 0), F.zero 2 0 (by decide), sub_zero]
    exact F.neg 2 3 (by decide)
  have h2_40 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [← F.hN 2 (x 4) (x 0), F.zero 2 0 (by decide), sub_zero]
    exact F.neg 2 4 (by decide)
  have h2_50 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [← F.hN 2 (x 5) (x 0), F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self]
  have h2_eq : ⟪F.N 2, x 3 - x 0⟫ = σ * ⟪F.N 2, x 4 - x 0⟫ := by
    rw [h30, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2_50, mul_zero,
      add_zero]
  have hσ0 : 0 < σ := by nlinarith
  have h4_30 : ⟪F.N 4, x 3 - x 0⟫ < 0 := by
    rw [← F.hN 4 (x 3) (x 0), F.zero 4 0 (by decide), sub_zero]
    exact F.neg 4 3 (by decide)
  have h4_50 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [← F.hN 4 (x 5) (x 0), F.zero 4 0 (by decide), sub_zero]
    exact F.neg 4 5 (by decide)
  have h4_40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have h4_eq : ⟪F.N 4, x 3 - x 0⟫ = τ * ⟪F.N 4, x 5 - x 0⟫ := by
    rw [h30, inner_add_right, real_inner_smul_right, real_inner_smul_right, h4_40, mul_zero,
      zero_add]
  have hτ0 : 0 < τ := by nlinarith
  exact ⟨σ, τ, hσ0, hσ, hτ0, h30⟩

private lemma hs_not_crown06_of_63_perp_w (F : S0xFac 9 s0x_S24 x)
    (h63 : ⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0)
    (hcr : C164Crown06 x) : False := by
  have h46_ne : x 4 - x 6 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 6))
  have hpos : 0 < ⟪x 4 - x 6, x 4 - x 3⟫ := by
    have hsplit : x 4 - x 3 = (x 4 - x 6) + (x 6 - x 3) := by abel
    have h63' : ⟪x 4 - x 6, x 6 - x 3⟫ = 0 := by rw [real_inner_comm]; exact h63.2
    rw [hsplit, inner_add_right, h63', add_zero]
    exact real_inner_self_pos.mpr h46_ne
  have hle : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ :=
    le_trans (le_max_right _ _) (hcr.trans (min_le_right _ _))
  rw [inner_sub_left] at hpos
  linarith

private lemma hs_not_crown06_of_50_perp (F : S0xFac 9 s0x_S24 x) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h50 : ⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0)
    (hcr : C164Crown06 x) : False := by
  obtain ⟨σ, τ, _, _, _, hσ1, h30⟩ := hs_sigma_lt_one F hc34
  have h43 : x 4 - x 3 = (1 - σ) • (x 4 - x 0) - τ • (x 5 - x 0) := by
    calc x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      _ = (x 4 - x 0) - (σ • (x 4 - x 0) + τ • (x 5 - x 0)) := by rw [h30]
      _ = (1 - σ) • (x 4 - x 0) - τ • (x 5 - x 0) := by module
  have h40_ne : x 4 - x 0 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 0))
  have hpos : 0 < ⟪x 4 - x 0, x 4 - x 3⟫ := by
    have h40_50 : ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
      rw [real_inner_comm]; exact h50.1
    rw [h43, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h40_50, mul_zero,
      sub_zero]
    exact mul_pos (sub_pos.mpr hσ1) (real_inner_self_pos.mpr h40_ne)
  have hle : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ :=
    le_trans (le_max_right _ _) (hcr.trans (min_le_left _ _))
  rw [inner_sub_left] at hpos
  linarith

/-- **Mode 2 `(3, 5)`:** under `oblX6 x 3 < oblX6 x 4`, `⟪F.N 4, x 3 - x 2⟫ < 0`,
and a `(3, 5)` persistent tie, either `¬ C164Crown06 x` or `¬ WallE_cell0536_t4_40_46 x F`. -/
theorem hs_persistTie_35 (F : S0xFac 9 s0x_S24 x) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h35 : ⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 3, hp_E1 x⟫ = ⟪x 5, hp_E1 x⟫) :
    ¬ C164Crown06 x ∨ ¬ WallE_cell0536_t4_40_46 x F := by
  by_cases hcr : C164Crown06 x
  · right
    obtain ⟨c, hc0, h35_eq, _, _⟩ := hs_persistTie_35_smul F h4 h35
    obtain ⟨l0, hl0, hl1, hfac0⟩ := hs_t4_fac_pos F h4
    have h35_lt : ∀ {l : ℝ},
        (∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫) →
        ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ <
          ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ := by
      intro l hfac
      have h7pos : 0 < ⟪-F.N 7, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ := hfac 4
      have h35_inner : ⟪x 3 - x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫ < 0 := by
        rw [h35_eq, real_inner_smul_left]
        rw [inner_neg_left, neg_pos] at h7pos
        exact mul_neg_of_pos_of_neg hc0 h7pos
      rw [inner_sub_left] at h35_inner
      linarith
    have h63_0 : ¬ (⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0) :=
      fun h63 => hs_not_crown06_of_63_perp_w F h63 hcr
    have h50_0 : ¬ (⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0) :=
      fun h50 => hs_not_crown06_of_50_perp F hc34 h50 hcr
    let vs : Fin 4 → ℝ³ := ![x 0 - x 6, x 6 - x 3, x 3 - x 5, x 5 - x 0]
    have hvs : ∀ j : Fin 4,
        ⟪vs j, x 4 - x 0⟫ ≠ ⟪vs j, x 4 - x 6⟫ ∨
          ⟪vs j, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ ≠ 0 := by
      intro j; fin_cases j <;> dsimp [vs]
      · left
        intro heq
        have h06_ne : x 0 - x 6 ≠ 0 :=
          sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (0 : Fin 7) ≠ 6))
        have hdiff : ⟪x 0 - x 6, (x 4 - x 0) - (x 4 - x 6)⟫ = 0 := by
          rw [inner_sub_right, heq, sub_self]
        have h60 : (x 4 - x 0) - (x 4 - x 6) = -(x 0 - x 6) := by abel
        rw [h60, inner_neg_right, neg_eq_zero] at hdiff
        exact (real_inner_self_pos.mpr h06_ne).ne' hdiff
      · by_cases hnz : ⟪x 6 - x 3, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ = 0
        · left
          intro heq
          apply h63_0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq] at hnz
          have h1 : ⟪x 6 - x 3, x 4 - x 6⟫ = 0 := by linarith
          exact ⟨heq.trans h1, h1⟩
        · exact Or.inr hnz
      · right
        have hlt := h35_lt hfac0
        rw [inner_sub_left]
        exact ne_of_lt (sub_neg.mpr hlt)
      · by_cases hnz : ⟪x 5 - x 0, (1 - l0) • (x 4 - x 0) + l0 • (x 4 - x 6)⟫ = 0
        · left
          intro heq
          apply h50_0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq] at hnz
          have h1 : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by linarith
          exact ⟨heq.trans h1, h1⟩
        · exact Or.inr hnz
    obtain ⟨l1, hl1_0, hl1_1, hfac1, hne1⟩ := hs_perturb_off_ties F hl0 hl1 hfac0 vs hvs
    have h06' : ⟪x 0, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠
        ⟪x 6, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ := by
      intro heq; exact hne1 0 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
    have h63' : ⟪x 6, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠
        ⟪x 3, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ := by
      intro heq; exact hne1 1 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
    have h35' : ⟪x 3, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠
        ⟪x 5, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ := by
      intro heq; exact hne1 2 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
    have h50' : ⟪x 5, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≠
        ⟪x 0, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ := by
      intro heq; exact hne1 3 (by dsimp [vs]; rw [inner_sub_left, heq, sub_self])
    have hnc03 : ¬ (max ⟪x 6, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫
          ⟪x 5, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫ ≤
        min ⟪x 0, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫
          ⟪x 3, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫) := by
      intro hcr'
      have := h35_lt hfac1
      linarith [le_max_right ⟪x 6, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫
          ⟪x 5, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫,
        min_le_right ⟪x 0, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫
          ⟪x 3, (1 - l1) • (x 4 - x 0) + l1 • (x 4 - x 6)⟫]
    have hnc65 := hs_not_crown65 F hl1_0 hl1_1 hfac1 h06' h63' h35' h50'
    exact not_wallE_0536_t4_of_non_crown F hl1_0 hl1_1 (Or.inl rfl)
      (fun i => Or.inl (hfac1 i)) h06' h63' h35' h50' hnc03 hnc65
  · exact Or.inl hcr

/-- **Mode 0 `(0, 6)`:** under `CbarIn x`, `0 < ⟪F.N 3, a2u x⟫`, `oblX6 x 3 < oblX6 x 4`,
`⟪F.N 4, x 3 - x 2⟫ < 0`, `C164K x ≤ 0`, and a `(0, 6)` persistent tie,
either `¬ C164Crown06 x` or `¬ WallE_cell0536_t4_40_46 x F`. -/
theorem hs_persistTie_06 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (ha3 : 0 < ⟪F.N 3, a2u x⟫) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hK : C164K x ≤ 0)
    (h06 : ⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, hp_E1 x⟫ = ⟪x 6, hp_E1 x⟫) :
    ¬ C164Crown06 x ∨ ¬ WallE_cell0536_t4_40_46 x F := by
  by_cases hcr : C164Crown06 x
  · right
    let T := M4.type24OfFac F
    have hh : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
    have hh0 : 0 < Fibre236.h236 x 0 := by rw [(Fibre236.h236_vals T).2.1]; linarith [hC.1]
    obtain ⟨c, _, h06_eq⟩ := hs_persistTie_06_smul F h4 h06
    have hwK_ne : hs_wK x ≠ 0 := by
      intro h0
      have hpos := hs_N0_wK_pos F hC
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have h06_wK : ⟪x 0 - x 6, hs_wK x⟫ = 0 := by
      rw [h06_eq, real_inner_smul_left, hs_N7_wK_zero F h4, mul_zero]
    have h40_46_wK : ⟪x 4 - x 0, hs_wK x⟫ = ⟪x 4 - x 6, hs_wK x⟫ := by
      have hsub : (x 4 - x 6) - (x 4 - x 0) = x 0 - x 6 := by abel
      have h0 : ⟪(x 4 - x 6) - (x 4 - x 0), hs_wK x⟫ = 0 := by rw [hsub, h06_wK]
      rw [inner_sub_left] at h0
      linarith
    have h46_wK : 0 < ⟪hs_wK x, x 4 - x 6⟫ := by
      have hself : 0 < ⟪hs_wK x, hs_wK x⟫ := real_inner_self_pos.mpr hwK_ne
      have hnorm : ⟪hs_wK x, hs_wK x⟫ = Fibre236.h236 x 0 * ⟪hs_wK x, x 4 - x 6⟫ := by
        have hw1 : ⟪hs_wK x, hs_wK x⟫ = ⟪Fibre236.h236 x 4 • (x 4 - x 0) +
            (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6), hs_wK x⟫ := rfl
        rw [hw1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h40_46_wK,
          real_inner_comm (x 4 - x 6) (hs_wK x)]
        ring
      rw [hnorm] at hself
      nlinarith
    have hN6 : 0 < ⟪-F.N 6, hs_wK x⟫ := hs_N6_wK_pos F hC h4 hh h46_wK
    obtain ⟨σ, τ, _, hσ1, hτ0, h30⟩ := hs_sigma_tau_pos F hc34
    have h50_wK : 0 < ⟪x 5 - x 0, hs_wK x⟫ := by
      have h34_wK : 0 ≤ ⟪x 3 - x 4, hs_wK x⟫ := by
        rw [real_inner_comm, ← neg_sub (x 4) (x 3), inner_neg_right, hs_inner_wK_43]
        linarith
      have h40_wK : 0 < ⟪x 4 - x 0, hs_wK x⟫ := by rw [h40_46_wK, real_inner_comm]; exact h46_wK
      have h30_wK : ⟪x 4 - x 0, hs_wK x⟫ ≤ ⟪x 3 - x 0, hs_wK x⟫ := by
        have hsplit : x 3 - x 0 = (x 3 - x 4) + (x 4 - x 0) := by abel
        rw [hsplit, inner_add_left]; linarith
      have hdec : ⟪x 3 - x 0, hs_wK x⟫ =
          σ * ⟪x 4 - x 0, hs_wK x⟫ + τ * ⟪x 5 - x 0, hs_wK x⟫ := by
        rw [h30, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have h63_nz : ¬ (⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0) :=
      fun h63 => hs_not_crown06_of_63_perp_w F h63 hcr
    have h35_nz : ¬ (⟪x 3 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 4 - x 6⟫ = 0) :=
      hs_h35_nz_06 F h4 h06
    have h50_nz : ¬ (⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0) := by
      intro ⟨h0, h1⟩
      have hzero : ⟪x 5 - x 0, hs_wK x⟫ = 0 := by
        have hwK_def : hs_wK x = Fibre236.h236 x 4 • (x 4 - x 0) +
            (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6) := rfl
        rw [hwK_def, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, h1,
          mul_zero, mul_zero, add_zero]
      linarith
    refine hs_not_wallE_t4_of_wK_germ F hC h4 hh hN6 (x 5 - x 0) h50_wK h63_nz h35_nz h50_nz ?_
    intro l _ _ _ h50_l hcr'
    rw [inner_sub_left] at h50_l
    linarith [le_max_right ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
        ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫,
      min_le_left ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
        ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫]
  · exact Or.inl hcr

/-- Shared `0536.t4` closer at `C164K x = 0` when `⟪x 4 - x 0, hs_wK x⟫ = 0`,
`⟪x 5 - x 0, hs_wK x⟫ = 0`, `⟪x 4 - x 6, x 4 - x 3⟫ = 0`, and `⟪x 4 - x 0, x 4 - x 3⟫ = 0`. -/
private lemma hs_not_wallE_t4_of_K0_ties (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hh : Fibre236.h236 x 4 < Fibre236.h236 x 0) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h40_wK : ⟪x 4 - x 0, hs_wK x⟫ = 0) (h50_wK : ⟪x 5 - x 0, hs_wK x⟫ = 0)
    (h46_43 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0) (h40_43 : ⟪x 4 - x 0, x 4 - x 3⟫ = 0) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  let T := M4.type24OfFac F
  have hh0 : 0 < Fibre236.h236 x 0 := by rw [(Fibre236.h236_vals T).2.1]; linarith [hC.1]
  have hh4 : 0 < Fibre236.h236 x 4 := hs_h236_4_pos F hC h4
  obtain ⟨σ, τ, _, hτ0, hst, hσ1, h30⟩ := hs_sigma_lt_one F hc34
  have hwK_ne : hs_wK x ≠ 0 := by
    intro h0
    have hpos := hs_N0_wK_pos F hC
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have h46_wK : 0 < ⟪hs_wK x, x 4 - x 6⟫ := by
    have hself : 0 < ⟪hs_wK x, hs_wK x⟫ := real_inner_self_pos.mpr hwK_ne
    have hnorm : ⟪hs_wK x, hs_wK x⟫ = Fibre236.h236 x 4 * ⟪x 4 - x 0, hs_wK x⟫ +
        (Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪hs_wK x, x 4 - x 6⟫ := by
      have hw1 : ⟪hs_wK x, hs_wK x⟫ = ⟪Fibre236.h236 x 4 • (x 4 - x 0) +
          (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6), hs_wK x⟫ := rfl
      rw [hw1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (x 4 - x 6) (hs_wK x)]
    rw [hnorm, h40_wK, mul_zero, zero_add] at hself
    nlinarith
  have hN6 : 0 < ⟪-F.N 6, hs_wK x⟫ := hs_N6_wK_pos F hC h4 hh h46_wK
  set lK := (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0
  have hlK0 : 0 < lK := div_pos (sub_pos.mpr hh) hh0
  have hlK1 : lK < 1 := by rw [div_lt_one hh0]; linarith
  set E0 := x 4 - x 0
  set E1 := x 4 - x 6
  set wK0 := (1 - lK) • E0 + lK • E1
  have hwK_lK : hs_wK x = Fibre236.h236 x 0 • wK0 := by
    dsimp [hs_wK, wK0, E0, E1, lK]
    have h0ne : Fibre236.h236 x 0 ≠ 0 := hh0.ne'
    calc Fibre236.h236 x 4 • (x 4 - x 0) + (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6)
        = (Fibre236.h236 x 0 * (1 - (Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 0) +
          (Fibre236.h236 x 0 * ((Fibre236.h236 x 0 - Fibre236.h236 x 4) / Fibre236.h236 x 0)) • (x 4 - x 6) := by
          congr 1
          · congr 1; field_simp [h0ne]; ring
          · congr 1; field_simp [h0ne]
      _ = Fibre236.h236 x 0 • ((1 - lK) • (x 4 - x 0) + lK • (x 4 - x 6)) := by
          dsimp [lK]; rw [smul_add, smul_smul, smul_smul]
  have hpos_lK : ∀ v : ℝ³, 0 < ⟪v, hs_wK x⟫ → 0 < ⟪v, wK0⟫ := by
    intro v hv; rw [hwK_lK, real_inner_smul_right] at hv
    exact (mul_pos_iff_of_pos_left hh0).mp hv
  have hzero_lK : ∀ v : ℝ³, ⟪v, hs_wK x⟫ = 0 → ⟪v, wK0⟫ = 0 := by
    intro v hv; rw [hwK_lK, real_inner_smul_right] at hv
    exact (mul_eq_zero.mp hv).resolve_left hh0.ne'
  have h40_wK0 : ⟪E0, wK0⟫ = 0 := hzero_lK E0 h40_wK
  have h46_wK0 : 0 < ⟪E1, wK0⟫ := hpos_lK E1 (by rw [real_inner_comm]; exact h46_wK)
  have h06_wK0 : 0 < ⟪x 0 - x 6, wK0⟫ := by
    have hsub : x 0 - x 6 = E1 - E0 := by dsimp [E1, E0]; abel
    rw [hsub, inner_sub_left, h40_wK0, sub_zero]; exact h46_wK0
  have h50_wK0 : ⟪x 5 - x 0, wK0⟫ = 0 := hzero_lK (x 5 - x 0) h50_wK
  have h30_wK0 : ⟪x 3 - x 0, wK0⟫ = 0 := by
    rw [h30, inner_add_left, real_inner_smul_left, real_inner_smul_left, h40_wK0, h50_wK0,
      mul_zero, mul_zero, add_zero]
  have h53_wK0 : ⟪x 5 - x 3, wK0⟫ = 0 := by
    have hsub : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
    rw [hsub, inner_sub_left, h50_wK0, h30_wK0, sub_zero]
  have h56_wK0 : 0 < ⟪x 5 - x 6, wK0⟫ := by
    have hadd : x 5 - x 6 = (x 5 - x 0) + (x 0 - x 6) := by abel
    rw [hadd, inner_add_left, h50_wK0, zero_add]; exact h06_wK0
  have h36_wK0 : 0 < ⟪x 3 - x 6, wK0⟫ := by
    have hadd : x 3 - x 6 = (x 3 - x 0) + (x 0 - x 6) := by abel
    rw [hadd, inner_add_left, h30_wK0, zero_add]; exact h06_wK0
  have hE0_ne : E0 ≠ 0 :=
    sub_ne_zero.mpr ((EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 0))
  have hE0_diff : ⟪E0, E1 - E0⟫ < 0 := by
    have h1 : 0 = (1 - lK) * ⟪E0, E0⟫ + lK * ⟪E0, E1⟫ := by
      rw [← h40_wK0]; dsimp [wK0]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h2 : lK * ⟪E0, E1 - E0⟫ = -⟪E0, E0⟫ := by
      rw [inner_sub_right]; linarith
    have hE0_pos : 0 < ⟪E0, E0⟫ := real_inner_self_pos.mpr hE0_ne
    exact (mul_neg_iff.mp (by rw [h2]; exact neg_neg_of_pos hE0_pos)).elim
      (fun ⟨_, hr⟩ => hr) (fun ⟨hl, _⟩ => absurd hl (not_lt_of_gt hlK0))
  have h43_diff : ⟪x 4 - x 3, E1 - E0⟫ = 0 := by
    have h1 : ⟪x 4 - x 3, E1⟫ = 0 := by rw [real_inner_comm]; exact h46_43
    have h2 : ⟪x 4 - x 3, E0⟫ = 0 := by rw [real_inner_comm]; exact h40_43
    rw [inner_sub_right, h1, h2, sub_zero]
  have h50_diff : ⟪x 5 - x 0, E1 - E0⟫ < 0 := by
    have hdec : τ • (x 5 - x 0) = (1 - σ) • E0 - (x 4 - x 3) := by
      have h1 : x 4 - x 3 = E0 - (x 3 - x 0) := by dsimp [E0]; abel
      rw [h1, h30]; dsimp [E0]; module
    have hinner : τ * ⟪x 5 - x 0, E1 - E0⟫ = (1 - σ) * ⟪E0, E1 - E0⟫ := by
      rw [← real_inner_smul_left, hdec, inner_sub_left, real_inner_smul_left, h43_diff, sub_zero]
    have hneg : τ * ⟪x 5 - x 0, E1 - E0⟫ < 0 := by
      rw [hinner]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hσ1) hE0_diff
    exact (mul_neg_iff.mp hneg).elim (fun ⟨_, hr⟩ => hr) (fun ⟨ht, _⟩ => absurd ht (not_lt_of_gt hτ0))
  have h53_diff : 0 < ⟪x 5 - x 3, E1 - E0⟫ := by
    have hdec : τ • (x 5 - x 3) = (1 - σ - τ) • E0 - (1 - τ) • (x 4 - x 3) := by
      have h1 : x 4 - x 3 = E0 - (x 3 - x 0) := by dsimp [E0]; abel
      calc τ • (x 5 - x 3) = τ • (x 5 - x 0) - τ • (x 3 - x 0) := by module
        _ = (x 3 - x 0 - σ • E0) - τ • (x 3 - x 0) := by rw [h30]; dsimp [E0]; module
        _ = (1 - τ) • (x 3 - x 0) - σ • E0 := by module
        _ = (1 - τ) • (E0 - (x 4 - x 3)) - σ • E0 := by dsimp [E0]; module
        _ = (1 - σ - τ) • E0 - (1 - τ) • (x 4 - x 3) := by module
    have hinner : τ * ⟪x 5 - x 3, E1 - E0⟫ = (1 - σ - τ) * ⟪E0, E1 - E0⟫ := by
      rw [← real_inner_smul_left, hdec, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        h43_diff, mul_zero, sub_zero]
    have hpos : 0 < τ * ⟪x 5 - x 3, E1 - E0⟫ := by
      rw [hinner]; exact mul_pos_of_neg_of_neg (by linarith) hE0_diff
    exact (mul_pos_iff_of_pos_left hτ0).mp hpos
  have h7_wK0 : ⟪-F.N 7, wK0⟫ = 0 :=
    hzero_lK (-F.N 7) (by rw [inner_neg_left, hs_N7_wK_zero F h4, neg_zero])
  have h7_diff : 0 < ⟪-F.N 7, E1 - E0⟫ := by
    have h7_E1 : 0 < ⟪-F.N 7, E1⟫ := by
      dsimp [E1]
      rw [inner_neg_left, neg_pos, ← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
      exact F.neg 7 4 (by decide)
    have h70' : (1 - lK) * ⟪-F.N 7, E0⟫ + lK * ⟪-F.N 7, E1⟫ = 0 := by
      rw [← h7_wK0]; dsimp [wK0]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h7_E0_neg : ⟪-F.N 7, E0⟫ < 0 := by
      have hneg : (1 - lK) * ⟪-F.N 7, E0⟫ < 0 := by
        have := mul_pos hlK0 h7_E1
        linarith
      exact (mul_neg_iff.mp hneg).elim (fun ⟨_, hr⟩ => hr) (fun ⟨hl, _⟩ => absurd hl (not_lt_of_gt (sub_pos.mpr hlK1)))
    rw [inner_sub_right]
    exact sub_pos.mpr (h7_E0_neg.trans h7_E1)
  have hpert : ∀ v : ℝ³, 0 < ⟪v, wK0⟫ →
      ∃ e > 0, ∀ t : ℝ, 0 < t → t < e →
        0 < ⟪v, (1 - (lK + t)) • E0 + (lK + t) • E1⟫ := by
    intro v hv
    have hw_eq : ∀ t : ℝ, (1 - (lK + t)) • E0 + (lK + t) • E1 = wK0 + t • (E1 - E0) := by
      intro t; dsimp [wK0]; module
    by_cases hd : 0 ≤ ⟪v, E1 - E0⟫
    · refine ⟨1, one_pos, fun t ht0 _ => ?_⟩
      rw [hw_eq t, inner_add_right, real_inner_smul_right]
      exact add_pos_of_pos_of_nonneg hv (mul_nonneg ht0.le hd)
    · have hd' : ⟪v, E1 - E0⟫ < 0 := lt_of_not_ge hd
      refine ⟨⟪v, wK0⟫ / (-⟪v, E1 - E0⟫), div_pos hv (neg_pos.mpr hd'), fun t ht0 hte => ?_⟩
      rw [hw_eq t, inner_add_right, real_inner_smul_right]
      have hlt : t * (-⟪v, E1 - E0⟫) < ⟪v, wK0⟫ := (lt_div_iff₀ (neg_pos.mpr hd')).mp hte
      linarith
  obtain ⟨e0, he0, hpe0⟩ := hpert (-F.N 0) (hpos_lK _ (hs_N0_wK_pos F hC))
  obtain ⟨e2, he2, hpe2⟩ := hpert (-F.N 2) (hpos_lK _ (hs_N2_wK_pos_of_h4_lt_h0 F hC h4 hh))
  obtain ⟨e5, he5, hpe5⟩ := hpert (-F.N 5) (hpos_lK _ (hs_N5_wK_pos F hC))
  obtain ⟨e6, he6, hpe6⟩ := hpert (-F.N 6) (hpos_lK _ hN6)
  obtain ⟨e06, he06, hpe06⟩ := hpert (x 0 - x 6) h06_wK0
  obtain ⟨e56, he56, hpe56⟩ := hpert (x 5 - x 6) h56_wK0
  obtain ⟨e36, he36, hpe36⟩ := hpert (x 3 - x 6) h36_wK0
  set e := min (1 - lK) (min (min e0 e2) (min (min e5 e6) (min e06 (min e56 e36))))
  have he : 0 < e := by
    simp only [e, lt_min_iff]; exact ⟨sub_pos.mpr hlK1, ⟨he0, he2⟩, ⟨he5, he6⟩, he06, he56, he36⟩
  set t := e / 2
  have ht0 : 0 < t := half_pos he
  have hte : t < e := half_lt_self he
  set l := lK + t
  have hl0 : 0 < l := by linarith
  have hl1 : l < 1 := by
    have : t < 1 - lK := lt_of_lt_of_le hte (min_le_left _ _)
    linarith
  have hwl_eq : (1 - l) • E0 + l • E1 = wK0 + t • (E1 - E0) := by
    dsimp [l, wK0]; module
  have hfac : ∀ i : Fin 5, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, (1 - l) • E0 + l • E1⟫ := by
    intro i; fin_cases i
    · exact hpe0 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
    · exact hpe2 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
    · exact hpe5 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))))
    · exact hpe6 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))))
    · change 0 < ⟪-F.N 7, (1 - l) • E0 + l • E1⟫
      rw [hwl_eq, inner_add_right, real_inner_smul_right, h7_wK0, zero_add]
      exact mul_pos ht0 h7_diff
  have h06_l : 0 < ⟪x 0 - x 6, (1 - l) • E0 + l • E1⟫ :=
    hpe06 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have h56_l : 0 < ⟪x 5 - x 6, (1 - l) • E0 + l • E1⟫ :=
    hpe56 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have h36_l : 0 < ⟪x 3 - x 6, (1 - l) • E0 + l • E1⟫ :=
    hpe36 t ht0 (lt_of_lt_of_le hte (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
  have h50_l : ⟪x 5 - x 0, (1 - l) • E0 + l • E1⟫ < 0 := by
    rw [hwl_eq, inner_add_right, real_inner_smul_right, h50_wK0, zero_add]
    exact mul_neg_of_pos_of_neg ht0 h50_diff
  have h53_l : 0 < ⟪x 5 - x 3, (1 - l) • E0 + l • E1⟫ := by
    rw [hwl_eq, inner_add_right, real_inner_smul_right, h53_wK0, zero_add]
    exact mul_pos ht0 h53_diff
  have h06' : ⟪x 0, (1 - l) • E0 + l • E1⟫ ≠ ⟪x 6, (1 - l) • E0 + l • E1⟫ := by
    rw [inner_sub_left] at h06_l; linarith
  have h63' : ⟪x 6, (1 - l) • E0 + l • E1⟫ ≠ ⟪x 3, (1 - l) • E0 + l • E1⟫ := by
    rw [inner_sub_left] at h36_l; linarith
  have h35' : ⟪x 3, (1 - l) • E0 + l • E1⟫ ≠ ⟪x 5, (1 - l) • E0 + l • E1⟫ := by
    rw [inner_sub_left] at h53_l; linarith
  have h50' : ⟪x 5, (1 - l) • E0 + l • E1⟫ ≠ ⟪x 0, (1 - l) • E0 + l • E1⟫ := by
    rw [inner_sub_left] at h50_l; linarith
  have hnc03 : ¬ (max ⟪x 6, (1 - l) • E0 + l • E1⟫ ⟪x 5, (1 - l) • E0 + l • E1⟫ ≤
      min ⟪x 0, (1 - l) • E0 + l • E1⟫ ⟪x 3, (1 - l) • E0 + l • E1⟫) := by
    intro hcr'
    rw [inner_sub_left] at h53_l
    linarith [le_max_right ⟪x 6, (1 - l) • E0 + l • E1⟫ ⟪x 5, (1 - l) • E0 + l • E1⟫,
      min_le_right ⟪x 0, (1 - l) • E0 + l • E1⟫ ⟪x 3, (1 - l) • E0 + l • E1⟫]
  have hnc65 := hs_not_crown65 F hl0 hl1 hfac h06' h63' h35' h50'
  exact not_wallE_0536_t4_of_non_crown F hl0 hl1 (Or.inl rfl)
    (fun i => Or.inl (hfac i)) h06' h63' h35' h50' hnc03 hnc65

/-- **Mode 1 `(5, 0)`:** under `CbarIn x`, `0 < ⟪F.N 3, a2u x⟫`, `oblX6 x 3 < oblX6 x 4`,
`⟪F.N 4, x 3 - x 2⟫ < 0`, `C164K x ≤ 0`, and a `(5, 0)` persistent tie,
either `¬ C164Crown06 x` or `¬ WallE_cell0536_t4_40_46 x F`. -/
theorem hs_persistTie_50 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (ha3 : 0 < ⟪F.N 3, a2u x⟫) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hK : C164K x ≤ 0)
    (h50 : ⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, hp_E1 x⟫ = ⟪x 0, hp_E1 x⟫) :
    ¬ C164Crown06 x ∨ ¬ WallE_cell0536_t4_40_46 x F := by
  by_cases hcr : C164Crown06 x
  · right
    let T := M4.type24OfFac F
    have hh : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
    have hh0 : 0 < Fibre236.h236 x 0 := by rw [(Fibre236.h236_vals T).2.1]; linarith [hC.1]
    have hh4 : 0 < Fibre236.h236 x 4 := hs_h236_4_pos F hC h4
    obtain ⟨c, _, h50_eq, _⟩ := hs_persistTie_50_smul F h4 h50
    obtain ⟨σ, τ, hσ0, _, _, hσ1, h30⟩ := hs_sigma_lt_one F hc34
    have h50_wK : ⟪x 5 - x 0, hs_wK x⟫ = 0 := by
      rw [h50_eq, real_inner_smul_left, hs_N7_wK_zero F h4, mul_zero]
    have hK_eq : C164K x = (1 - σ) * ⟪x 4 - x 0, hs_wK x⟫ := by
      rw [← hs_inner_wK_43]
      have h43 : x 4 - x 3 = (1 - σ) • (x 4 - x 0) - τ • (x 5 - x 0) := by
        calc x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
          _ = (x 4 - x 0) - (σ • (x 4 - x 0) + τ • (x 5 - x 0)) := by rw [h30]
          _ = (1 - σ) • (x 4 - x 0) - τ • (x 5 - x 0) := by module
      rw [real_inner_comm, h43, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        h50_wK, mul_zero, sub_zero]
    rcases lt_or_eq_of_le hK with hK_lt | hK_eq0
    · have h40_wK_lt : ⟪x 4 - x 0, hs_wK x⟫ < 0 := by nlinarith
      have hwK_ne : hs_wK x ≠ 0 := by
        intro h0
        have hpos := hs_N0_wK_pos F hC
        rw [h0, inner_zero_right] at hpos
        exact lt_irrefl 0 hpos
      have h46_wK : 0 < ⟪hs_wK x, x 4 - x 6⟫ := by
        have hself : 0 < ⟪hs_wK x, hs_wK x⟫ := real_inner_self_pos.mpr hwK_ne
        have hnorm : ⟪hs_wK x, hs_wK x⟫ = Fibre236.h236 x 4 * ⟪x 4 - x 0, hs_wK x⟫ +
            (Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪hs_wK x, x 4 - x 6⟫ := by
          have hw1 : ⟪hs_wK x, hs_wK x⟫ = ⟪Fibre236.h236 x 4 • (x 4 - x 0) +
              (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6), hs_wK x⟫ := rfl
          rw [hw1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (x 4 - x 6) (hs_wK x)]
        rw [hnorm] at hself
        nlinarith
      have hN6 : 0 < ⟪-F.N 6, hs_wK x⟫ := hs_N6_wK_pos F hC h4 hh h46_wK
      have h53_wK : 0 < ⟪x 5 - x 3, hs_wK x⟫ := by
        have h30_wK : ⟪x 3 - x 0, hs_wK x⟫ = σ * ⟪x 4 - x 0, hs_wK x⟫ := by
          rw [h30, inner_add_left, real_inner_smul_left, real_inner_smul_left, h50_wK, mul_zero,
            add_zero]
        have hsplit : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
        rw [hsplit, inner_sub_left, h50_wK, h30_wK, zero_sub]
        nlinarith
      have h63_nz : ¬ (⟪x 6 - x 3, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 3, x 4 - x 6⟫ = 0) :=
        fun h63 => hs_not_crown06_of_63_perp_w F h63 hcr
      have h50_nz : ¬ (⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 4 - x 6⟫ = 0) :=
        fun h50' => hs_not_crown06_of_50_perp F hc34 h50' hcr
      have h35_nz : ¬ (⟪x 3 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 4 - x 6⟫ = 0) := by
        intro ⟨h0, h1⟩
        have hzero : ⟪x 5 - x 3, hs_wK x⟫ = 0 := by
          have hwK_def : hs_wK x = Fibre236.h236 x 4 • (x 4 - x 0) +
              (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6) := rfl
          have h0' : ⟪x 5 - x 3, x 4 - x 0⟫ = 0 := by
            rw [← neg_sub (x 3) (x 5), inner_neg_left, h0, neg_zero]
          have h1' : ⟪x 5 - x 3, x 4 - x 6⟫ = 0 := by
            rw [← neg_sub (x 3) (x 5), inner_neg_left, h1, neg_zero]
          rw [hwK_def, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0', h1',
            mul_zero, mul_zero, add_zero]
        linarith
      refine hs_not_wallE_t4_of_wK_germ F hC h4 hh hN6 (x 5 - x 3) h53_wK h63_nz h35_nz h50_nz ?_
      intro l _ _ _ h53_l hcr'
      rw [inner_sub_left] at h53_l
      linarith [le_max_right ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
          ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫,
        min_le_right ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫
          ⟪x 3, (1 - l) • (x 4 - x 0) + l • (x 4 - x 6)⟫]
    · have h40_wK_0 : ⟪x 4 - x 0, hs_wK x⟫ = 0 := by
        rw [hK_eq0] at hK_eq
        exact (mul_eq_zero.mp hK_eq.symm).resolve_left (sub_ne_zero.mpr hσ1.ne')
      have h46_43_le : ⟪x 4 - x 6, x 4 - x 3⟫ ≤ 0 := by
        have hle : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ :=
          le_trans (le_max_right _ _) (hcr.trans (min_le_right _ _))
        rw [inner_sub_left]; linarith
      have h40_43_le : ⟪x 4 - x 0, x 4 - x 3⟫ ≤ 0 := by
        have hle : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ :=
          le_trans (le_max_right _ _) (hcr.trans (min_le_left _ _))
        rw [inner_sub_left]; linarith
      have hK_split : C164K x = (Fibre236.h236 x 0 - Fibre236.h236 x 4) * ⟪x 4 - x 6, x 4 - x 3⟫ +
          Fibre236.h236 x 4 * ⟪x 4 - x 0, x 4 - x 3⟫ := by
        rw [← hs_inner_wK_43]
        have hwK_def : hs_wK x = Fibre236.h236 x 4 • (x 4 - x 0) +
            (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6) := rfl
        rw [hwK_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
      have h46_43_0 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0 := by nlinarith
      have h40_43_0 : ⟪x 4 - x 0, x 4 - x 3⟫ = 0 := by nlinarith
      exact hs_not_wallE_t4_of_K0_ties F hC hh hc34 h4 h40_wK_0 h50_wK h46_43_0 h40_43_0
  · exact Or.inl hcr

/-- **Triple point (`Ob1u3TriplePt`):** under `CbarIn x`, `0 < ⟪F.N 3, a2u x⟫`,
`oblX6 x 3 < oblX6 x 4`, `⟪F.N 4, x 3 - x 2⟫ < 0`, and `Ob1u3TriplePt x F`,
`¬ WallE_cell0536_t4_40_46 x F` holds unconditionally (no crown needed). -/
theorem hs_triplePt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (ha3 : 0 < ⟪F.N 3, a2u x⟫) (hc34 : oblX6 x 3 < oblX6 x 4)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hT : Ob1u3TriplePt x F) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  have hh : Fibre236.h236 x 4 < Fibre236.h236 x 0 := h236_lt_of_phi3u F ha3
  have h46_43 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0 := by
    rw [inner_sub_left, hT.2.2.2, sub_self]
  have h40_43 : ⟪x 4 - x 0, x 4 - x 3⟫ = 0 := by
    rw [inner_sub_left, hT.2.2.1, sub_self]
  have h41 : 0 < ⟪F.N 4, x 6 - x 2⟫ := a236_N4_E1 F
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm0 : 0 < faceV3L4 F := by
    rw [faceV3L4]
    exact div_pos_of_neg_of_neg h4 hd
  have hw4_0 : a2w4 x F ≠ 0 := by
    intro h0
    have h6_w4 : ⟪F.N 6, a2w4 x F⟫ < 0 := by
      have h63 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
        rw [← F.hN 6 (x 3) (x 2), F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]
      have h66 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
        rw [← F.hN 6 (x 6) (x 2), F.zero 6 2 (by decide), sub_zero]
        exact F.neg 6 6 (by decide)
      rw [a2w4, inner_a236Seg, h63, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hm0 h66
    rw [h0, inner_zero_right] at h6_w4
    exact lt_irrefl 0 h6_w4
  have hN4_w4 : ⟪a2w4 x F, F.N 4⟫ = 0 := by
    rw [real_inner_comm, a2w4, inner_a236Seg, faceV3L4]
    have hne : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ ≠ 0 := hd.ne
    field_simp [hne]; ring
  have hN7_w4 : ⟪a2w4 x F, F.N 7⟫ = 0 := by
    rw [real_inner_comm, a2w4, inner_a236Seg]
    have h73 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    have h76 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
      rw [← F.hN 7 (x 6) (x 2), F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
    rw [h73, h76, mul_zero, mul_zero, add_zero]
  have hN4_wK : ⟪hs_wK x, F.N 4⟫ = 0 := by
    have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 0), F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    have h46 : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
      rw [← F.hN 4 (x 4) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), sub_self]
    have hw1 : hs_wK x = Fibre236.h236 x 4 • (x 4 - x 0) +
        (Fibre236.h236 x 0 - Fibre236.h236 x 4) • (x 4 - x 6) := rfl
    rw [real_inner_comm, hw1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      h40, h46, mul_zero, mul_zero, add_zero]
  have hN7_wK : ⟪hs_wK x, F.N 7⟫ = 0 := by rw [real_inner_comm]; exact hs_N7_wK_zero F h4
  have hcr47_ne : cross (F.N 4) (F.N 7) ≠ 0 := by
    intro h0
    have heq := hs_cross_eq_zero_smul (x 3 - x 2) (F.N 4) (F.N 7) h0
    have h73 : ⟪x 3 - x 2, F.N 7⟫ = 0 := by
      rw [real_inner_comm, ← F.hN 7 (x 3) (x 2), F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
    rw [h73, zero_smul] at heq
    have h43' : ⟪x 3 - x 2, F.N 4⟫ ≠ 0 := by rw [real_inner_comm]; exact h4.ne
    have hN7_0 : F.N 7 = 0 := (smul_eq_zero.mp heq).resolve_left h43'
    have h74 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
      rw [← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide), sub_zero]
      exact F.neg 7 4 (by decide)
    rw [hN7_0, inner_zero_left] at h74
    exact lt_irrefl 0 h74
  have hwK_ne : hs_wK x ≠ 0 := by
    intro h0
    have hpos := hs_N0_wK_pos F hC
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hcr_w4 : ∃ t1 : ℝ, t1 ≠ 0 ∧ cross (F.N 4) (F.N 7) = t1 • a2w4 x F := by
    have hcr0 : cross (a2w4 x F) (cross (F.N 4) (F.N 7)) = 0 := by
      rw [hs_cross_cross_eq, hN7_w4, hN4_w4, zero_smul, zero_smul, sub_self]
    have heq := hs_cross_eq_zero_smul (a2w4 x F) (a2w4 x F) (cross (F.N 4) (F.N 7)) hcr0
    have hself : ⟪a2w4 x F, a2w4 x F⟫ ≠ 0 := (real_inner_self_pos.mpr hw4_0).ne'
    refine ⟨⟪a2w4 x F, cross (F.N 4) (F.N 7)⟫ / ⟪a2w4 x F, a2w4 x F⟫, ?_, ?_⟩
    · intro h0
      have hnum : ⟪a2w4 x F, cross (F.N 4) (F.N 7)⟫ = 0 := by
        rcases div_eq_zero_iff.mp h0 with h | h <;> first | exact h | exact absurd h hself
      rw [hnum, zero_smul] at heq
      exact hcr47_ne ((smul_eq_zero.mp heq).resolve_left hself)
    · rw [div_eq_inv_mul, ← smul_smul, ← heq, smul_smul, inv_mul_cancel₀ hself, one_smul]
  have hcr_wK : ∃ t2 : ℝ, t2 ≠ 0 ∧ cross (F.N 4) (F.N 7) = t2 • hs_wK x := by
    have hcr0 : cross (hs_wK x) (cross (F.N 4) (F.N 7)) = 0 := by
      rw [hs_cross_cross_eq, hN7_wK, hN4_wK, zero_smul, zero_smul, sub_self]
    have heq := hs_cross_eq_zero_smul (hs_wK x) (hs_wK x) (cross (F.N 4) (F.N 7)) hcr0
    have hself : ⟪hs_wK x, hs_wK x⟫ ≠ 0 := (real_inner_self_pos.mpr hwK_ne).ne'
    refine ⟨⟪hs_wK x, cross (F.N 4) (F.N 7)⟫ / ⟪hs_wK x, hs_wK x⟫, ?_, ?_⟩
    · intro h0
      have hnum : ⟪hs_wK x, cross (F.N 4) (F.N 7)⟫ = 0 := by
        rcases div_eq_zero_iff.mp h0 with h | h <;> first | exact h | exact absurd h hself
      rw [hnum, zero_smul] at heq
      exact hcr47_ne ((smul_eq_zero.mp heq).resolve_left hself)
    · rw [div_eq_inv_mul, ← smul_smul, ← heq, smul_smul, inv_mul_cancel₀ hself, one_smul]
  obtain ⟨t1, _, ht1⟩ := hcr_w4
  obtain ⟨t2, ht2_ne, ht2⟩ := hcr_wK
  have hwK_eq_w4 : hs_wK x = (t1 / t2) • a2w4 x F := by
    calc hs_wK x = t2⁻¹ • (t2 • hs_wK x) := by rw [smul_smul, inv_mul_cancel₀ ht2_ne, one_smul]
      _ = t2⁻¹ • (t1 • a2w4 x F) := by rw [← ht2, ht1]
      _ = (t1 / t2) • a2w4 x F := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  have h50_w4 : ⟪x 5 - x 0, a2w4 x F⟫ = 0 := by
    rw [inner_sub_left, hT.2.1, sub_self]
  have h30_w4 : ⟪x 3 - x 0, a2w4 x F⟫ = 0 := by
    have hsplit : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    have h35 : ⟪x 3 - x 5, a2w4 x F⟫ = 0 := by rw [inner_sub_left, hT.1, sub_self]
    rw [hsplit, inner_add_left, h35, h50_w4, add_zero]
  obtain ⟨σ, τ, hσ0, _, _, h30⟩ := hs_sigma_tau_pos F hc34
  have h40_w4 : ⟪x 4 - x 0, a2w4 x F⟫ = 0 := by
    have hdec : ⟪x 3 - x 0, a2w4 x F⟫ =
        σ * ⟪x 4 - x 0, a2w4 x F⟫ + τ * ⟪x 5 - x 0, a2w4 x F⟫ := by
      rw [h30, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [h30_w4, h50_w4, mul_zero, add_zero] at hdec
    exact (mul_eq_zero.mp hdec.symm).resolve_left hσ0.ne'
  have h40_wK : ⟪x 4 - x 0, hs_wK x⟫ = 0 := by
    rw [hwK_eq_w4, real_inner_smul_right, h40_w4, mul_zero]
  have h50_wK : ⟪x 5 - x 0, hs_wK x⟫ = 0 := by
    rw [hwK_eq_w4, real_inner_smul_right, h50_w4, mul_zero]
  exact hs_not_wallE_t4_of_K0_ties F hC hh hc34 h4 h40_wK h50_wK h46_43 h40_43

/-- **Main Task HS theorem (`OB1UTieWR`):** bridges `hr_tieWR_close` to `OB1UTieWR` under the
weak crown `C164Crown06 x`. -/
theorem hs_ob1UTieWR : OB1UTieWR := by
  intro x F hC _ _ hres hshape h4 hK htie
  have ha3 : 0 < ⟪F.N 3, a2u x⟫ := hres.2.1
  have hc34 : oblX6 x 3 < oblX6 x 4 := hshape.1
  have wrap : ¬ WallE_cell0536_t4_40_46 x F → OB1CloseWallsX x F :=
    fun hw => Or.inl (by simp only [OB1CloseWalls]; tauto)
  rcases htie with (h06 | h63 | h35 | h50) | hT
  · exact (hs_persistTie_06 F hC ha3 hc34 h4 hK h06).elim Or.inl (fun hw => Or.inr (wrap hw))
  · exact absurd h63 (hp_no_persistTie_63 F h4)
  · exact (hs_persistTie_35 F hc34 h4 h35).elim Or.inl (fun hw => Or.inr (wrap hw))
  · exact (hs_persistTie_50 F hC ha3 hc34 h4 hK h50).elim Or.inl (fun hw => Or.inr (wrap hw))
  · exact Or.inr (wrap (hs_triplePt F hC ha3 hc34 h4 hT))

end Minimality.T24.Cell


