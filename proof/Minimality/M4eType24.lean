module

public import Minimality.M4dType24
public import Minimality.M4cType24

@[expose] public section

/-!
# Type 24: A12 lemmas (`M4eType24`)

Formalizes the refereed A12 lemmas from `A12-REFEREE.md` §5:
1. `tie1_bound` (`E05-Tie1`): A1 tie closure U-bound at `z2(w05) = z5(w05) > z4(w05)`;
2. `lexAny_or_split_E3426` and `isRupert_of_E3426` (`E34-26`: A2, `a3 > a4`);
3. `nu346b`, `splitAny24_E3412`, and `isRupert_of_E3412` (`E34-12`: A2, `a3 ≤ a4`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.LexCell Minimality.H21 Minimality.H24.SAT
  Minimality.T24.SAT Minimality.T24.RCell Minimality.Split Minimality.T24.M4
  Minimality.T24.A7 Minimality.T24.A8

namespace Minimality.T24.A12

noncomputable def nu346b (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)

/-! ### Helper: non-vanishing on a basis in `ℝ³` -/

private theorem basis_inner_ne_zero {u v w r : ℝ³}
    (hdet : det3 u v w ≠ 0) (hr : r ≠ 0)
    (hu : ⟪r, u⟫ = 0) (hv : ⟪r, v⟫ = 0) : ⟪r, w⟫ ≠ 0 := by
  intro hw
  have h0 : det3 u v w * r 0 = 0 := by
    have hu' : r 0 * u 0 + r 1 * u 1 + r 2 * u 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hu
    have hv' : r 0 * v 0 + r 1 * v 1 + r 2 * v 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hv
    have hw' : r 0 * w 0 + r 1 * w 1 + r 2 * w 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hw
    simp only [det3_expand]
    linear_combination (v 1 * w 2 - v 2 * w 1) * hu' + (w 1 * u 2 - w 2 * u 1) * hv' +
      (u 1 * v 2 - u 2 * v 1) * hw'
  have h1 : det3 u v w * r 1 = 0 := by
    have hu' : r 0 * u 0 + r 1 * u 1 + r 2 * u 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hu
    have hv' : r 0 * v 0 + r 1 * v 1 + r 2 * v 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hv
    have hw' : r 0 * w 0 + r 1 * w 1 + r 2 * w 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hw
    simp only [det3_expand]
    linear_combination (v 2 * w 0 - v 0 * w 2) * hu' + (w 2 * u 0 - w 0 * u 2) * hv' +
      (u 2 * v 0 - u 0 * v 2) * hw'
  have h2 : det3 u v w * r 2 = 0 := by
    have hu' : r 0 * u 0 + r 1 * u 1 + r 2 * u 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hu
    have hv' : r 0 * v 0 + r 1 * v 1 + r 2 * v 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hv
    have hw' : r 0 * w 0 + r 1 * w 1 + r 2 * w 2 = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        mul_comm] using hw
    simp only [det3_expand]
    linear_combination (v 0 * w 1 - v 1 * w 0) * hu' + (w 0 * u 1 - w 1 * u 0) * hv' +
      (u 0 * v 1 - u 1 * v 0) * hw'
  have hr0 : r 0 = 0 := (mul_eq_zero.mp h0).resolve_left hdet
  have hr1 : r 1 = 0 := (mul_eq_zero.mp h1).resolve_left hdet
  have hr2 : r 2 = 0 := (mul_eq_zero.mp h2).resolve_left hdet
  apply hr; ext i; fin_cases i <;> assumption

/-! ### Part 1: `tie1_bound` (`E05-Tie1`) -/

private theorem tie1_tilt_exists {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (ha5 : 1 < oblX0 x 5) (ha4 : oblX0 x 4 < 1)
    (hpos : 0 < ⟪x 2 - x 5, x 4 - x 0⟫ ∨ 0 < ⟪x 2 - x 5, x 6 - x 2⟫) :
    ∃ lam1 lam2 : ℝ, 0 < lam1 ∧ 0 < lam2 ∧
      0 < ⟪x 2 - x 5, lam1 • (x 4 - x 0) + lam2 • (x 6 - x 2)⟫ ∧
      (⟪x 6 - x 5, x 5 - x 0⟫ = 0 →
        ⟪x 6 - x 5, lam1 • (x 4 - x 0) + lam2 • (x 6 - x 2)⟫ ≠ 0) := by
  have T := type24OfFac F
  let w05 := x 5 - x 0
  let w04 := x 4 - x 0
  let w26 := x 6 - x 2
  have hdet_w : det3 w05 w04 w26 = det24 x * (nC x - nB x) := by
    have hrep : ∀ v : Fin 7, x v - x 1 =
        oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
      intro v; rw [T.rep v]; abel
    have hw05 : w05 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by
      dsimp [w05]; rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hrep 5]; module
    have hw04 : w04 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) := by
      dsimp [w04]; rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hrep 4]; module
    have hw26 : w26 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by
      dsimp [w26]; module
    conv_lhs => arg 1; rw [hw05]
    conv_lhs => arg 2; rw [hw04]
    conv_lhs => arg 3; rw [hw26]
    rw [M4.det3_frame x (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5)
      (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) 0 (-1) 1]
    dsimp [nC, nB]; ring
  have hnc : 0 < nC x := nC_pos_of F ha4.le ha5
  have hnb : nB x < 0 := by
    have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    dsimp [nB]; nlinarith
  have hdet_ne : det3 w05 w04 w26 ≠ 0 := by
    rw [hdet_w]; exact mul_ne_zero T.det_ne (by linarith)
  have h0_ex : ∃ l1 l2 : ℝ, 0 < l1 ∧ 0 < l2 ∧ 0 < ⟪x 2 - x 5, l1 • w04 + l2 • w26⟫ := by
    rcases hpos with h1 | h2
    · let a := ⟪x 2 - x 5, w04⟫
      let b := ⟪x 2 - x 5, w26⟫
      by_cases hb : 0 ≤ b
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith⟩
      · push Not at hb
        refine ⟨1, a / (2 * (-b)), zero_lt_one, div_pos h1 (by linarith), ?_⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hcalc : 1 * a + (a / (2 * (-b))) * b = a / 2 := by field_simp [hb.ne]; ring
        dsimp [a, b] at hcalc ⊢; rw [hcalc]; linarith
    · let a := ⟪x 2 - x 5, w04⟫
      let b := ⟪x 2 - x 5, w26⟫
      by_cases ha : 0 ≤ a
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith⟩
      · push Not at ha
        refine ⟨b / (2 * (-a)), 1, div_pos h2 (by linarith), zero_lt_one, ?_⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hcalc : (b / (2 * (-a))) * a + 1 * b = b / 2 := by field_simp [ha.ne]; ring
        dsimp [a, b] at hcalc ⊢; rw [hcalc]; linarith
  obtain ⟨l1, l2, hl1, hl2, hlpos⟩ := h0_ex
  by_cases hsub : ⟪x 6 - x 5, w05⟫ = 0
  · have h65_ne : x 6 - x 5 ≠ 0 := sub_ne_zero.mpr (T.inj.ne (by decide))
    by_cases hcur : ⟪x 6 - x 5, l1 • w04 + l2 • w26⟫ ≠ 0
    · exact ⟨l1, l2, hl1, hl2, hlpos, fun _ => hcur⟩
    · push Not at hcur
      have hnot_both : ⟪x 6 - x 5, w04⟫ ≠ 0 ∨ ⟪x 6 - x 5, w26⟫ ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact basis_inner_ne_zero hdet_ne h65_ne hsub hboth.1 hboth.2
      have hcur' : l1 * ⟪x 6 - x 5, w04⟫ + l2 * ⟪x 6 - x 5, w26⟫ = 0 := by
        simpa only [inner_add_right, real_inner_smul_right] using hcur
      let v25 := ⟪x 2 - x 5, l1 • w04 + l2 • w26⟫
      rcases hnot_both with hw04_ne | hw26_ne
      · let d := if 0 ≤ ⟪x 2 - x 5, w04⟫ then 1 else v25 / (2 * (-⟪x 2 - x 5, w04⟫))
        have hd_pos : 0 < d := by
          dsimp [d]; split_ifs with h
          · exact zero_lt_one
          · exact div_pos hlpos (by linarith)
        refine ⟨l1 + d, l2, by linarith, hl2, ?_, fun _ => ?_⟩
        · simp only [add_smul, inner_add_right, real_inner_smul_right]
          dsimp [d] at hd_pos ⊢; split_ifs with h
          · have : 0 ≤ ⟪x 2 - x 5, w04⟫ := h
            have : v25 = l1 * ⟪x 2 - x 5, w04⟫ + l2 * ⟪x 2 - x 5, w26⟫ := by
              dsimp [v25]; simp only [inner_add_right, real_inner_smul_right]
            linarith
          · have ha_neg : ⟪x 2 - x 5, w04⟫ < 0 := lt_of_not_ge h
            have hcalc : v25 / (2 * (-⟪x 2 - x 5, w04⟫)) * ⟪x 2 - x 5, w04⟫ + v25 = v25 / 2 := by
              field_simp [ha_neg.ne]; ring
            have hv25 : v25 = l1 * ⟪x 2 - x 5, w04⟫ + l2 * ⟪x 2 - x 5, w26⟫ := by
              dsimp [v25]; simp only [inner_add_right, real_inner_smul_right]
            linarith
        · simp only [add_smul, inner_add_right, real_inner_smul_right]
          have : l1 * ⟪x 6 - x 5, w04⟫ + d * ⟪x 6 - x 5, w04⟫ + l2 * ⟪x 6 - x 5, w26⟫ =
              d * ⟪x 6 - x 5, w04⟫ := by linarith
          rw [this]
          exact mul_ne_zero hd_pos.ne' hw04_ne
      · let d := if 0 ≤ ⟪x 2 - x 5, w26⟫ then 1 else v25 / (2 * (-⟪x 2 - x 5, w26⟫))
        have hd_pos : 0 < d := by
          dsimp [d]; split_ifs with h
          · exact zero_lt_one
          · exact div_pos hlpos (by linarith)
        refine ⟨l1, l2 + d, hl1, by linarith, ?_, fun _ => ?_⟩
        · simp only [add_smul, inner_add_right, real_inner_smul_right]
          dsimp [d] at hd_pos ⊢; split_ifs with h
          · have : v25 = l1 * ⟪x 2 - x 5, w04⟫ + l2 * ⟪x 2 - x 5, w26⟫ := by
              dsimp [v25]; simp only [inner_add_right, real_inner_smul_right]
            linarith
          · have hb_neg : ⟪x 2 - x 5, w26⟫ < 0 := lt_of_not_ge h
            have hcalc : v25 + v25 / (2 * (-⟪x 2 - x 5, w26⟫)) * ⟪x 2 - x 5, w26⟫ = v25 / 2 := by
              field_simp [hb_neg.ne]; ring
            have hv25 : v25 = l1 * ⟪x 2 - x 5, w04⟫ + l2 * ⟪x 2 - x 5, w26⟫ := by
              dsimp [v25]; simp only [inner_add_right, real_inner_smul_right]
            linarith
        · simp only [add_smul, inner_add_right, real_inner_smul_right]
          have : l1 * ⟪x 6 - x 5, w04⟫ + (l2 * ⟪x 6 - x 5, w26⟫ + d * ⟪x 6 - x 5, w26⟫) =
              d * ⟪x 6 - x 5, w26⟫ := by linarith
          rw [this]
          exact mul_ne_zero hd_pos.ne' hw26_ne
  · exact ⟨l1, l2, hl1, hl2, hlpos, fun h => absurd h hsub⟩

private theorem robUniLex_five_twopeak_lex3 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h04 : (z 0).1 < (z 4).1) (h14 : (z 1).1 < (z 4).1)
    (h43 : LexLt3 (z 4) (z 3)) (h42 : LexLt3 (z 4) (z 2)) :
    RobUniLex z := by
  have h43_le : (z 4).1 ≤ (z 3).1 := by
    rcases h43 with h | ⟨h, _⟩ <;> linarith
  have h42_le : (z 4).1 ≤ (z 2).1 := by
    rcases h42 with h | ⟨h, _⟩ <;> linarith
  have h03 : LexLt3 (z 0) (z 3) := Or.inl (by linarith)
  have h02 : LexLt3 (z 0) (z 2) := Or.inl (by linarith)
  have h13 : LexLt3 (z 1) (z 3) := Or.inl (by linarith)
  have h12 : LexLt3 (z 1) (z 2) := Or.inl (by linarith)
  have h04' : LexLt3 (z 0) (z 4) := Or.inl (sub_pos.mpr h04)
  have h14' : LexLt3 (z 1) (z 4) := Or.inl (sub_pos.mpr h14)
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl]
  all_goals first
    | exact Or.inl h02 | exact Or.inl h12 | exact Or.inl h13
    | exact Or.inr (Or.inl h03) | exact Or.inr (Or.inl h04')
    | exact Or.inr (Or.inl h14') | exact Or.inr (Or.inl h43)
    | exact Or.inr (Or.inr (Or.inl h03))
    | exact Or.inr (Or.inr (Or.inl h04')) | exact Or.inr (Or.inr (Or.inl h42))
    | exact Or.inr (Or.inr (Or.inl h43))
    | exact Or.inr (Or.inr (Or.inr h12))

/-! ### Part 2: `lexAny_or_split_E3426` and `isRupert_of_E3426` (`E34-26`) -/

/-! ### Part 3: `splitAny24_E3412` and `isRupert_of_E3412` (`E34-12`) -/

end Minimality.T24.A12
