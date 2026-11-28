module

public import Minimality.Type24CorePieces27
public import Minimality.RimFromSigns

/-!
# Type 24 Core Pieces 28 (Task HN)

Refutation of **both** no-tie `E₀` crowns on the `φ₄(E₀) > 0` U branch (in fact, for **every**
`w ∈ ℝ³` and **every** `F : S0xFac 9 s0x_S24 x` with `0 < omega3 x` and `0 < omega5 x`, without
needing `H24K.SAT.OB1`, `A236E`, `FaceUCrownE0`, `1 < oblX2 x 3`, `0 < ⟪F.N 3, a2u x⟫`,
`oblX6 x 3 < oblX6 x 4`, `oblX0 x 3 < oblX0 x 4`, or `0 < ⟪F.N 4, E₀⟫`):

- **`hn_radon_023_56`:** Every `F : S0xFac 9 s0x_S24 x` with `0 < omega3 x` and `0 < omega5 x`
  carries a strict positive Radon partition between `{x 0, x 2, x 3}` and `{x 5, x 6}`:
  `hn_alpha0 • x 0 + hn_alpha2 • x 2 + hn_alpha3 • x 3 = hn_beta5 • x 5 + hn_beta6 • x 6`
  with all five weights strictly positive (`> 0` from `F.neg 7 5`, `F.neg 4 5` + `lemmaM_quad_decomp`,
  `0 < omega5 x`, `0 < omega3 x`, and `F.neg 2 3`) and `hn_alpha0 + hn_alpha2 + hn_alpha3 = hn_beta5 + hn_beta6`.
- **`hn_not_crown_a`:** For every `w : ℝ³`, `¬ (max ⟪x 5, w⟫ ⟪x 6, w⟫ < min ⟪x 0, w⟫ (min ⟪x 2, w⟫ ⟪x 3, w⟫))`.
- **`hn_not_crown_b`:** For every `w : ℝ³`, `¬ (max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) < min ⟪x 5, w⟫ ⟪x 6, w⟫)`.
- **`hn_witness`:** The minimal hypotheses (`S0xFac 9 s0x_S24 hm_x`, `0 < omega3 hm_x`, `0 < omega5 hm_x`)
  hold jointly at `(hm_x, hm_F)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.RimFromSigns

variable {x : Fin 7 → ℝ³}

/-! ## Radon partition weights between `{x 0, x 2, x 3}` and `{x 5, x 6}` -/

noncomputable def hn_alpha0 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX2 x 3 + oblX6 x 3 - 1) * oblX0 x 5 - (oblX2 x 5 + oblX6 x 5 - 1) * oblX0 x 3

noncomputable def hn_alpha2 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX0 x 3 + oblX6 x 3 - 1) * oblX2 x 5 - (oblX0 x 5 + oblX6 x 5 - 1) * oblX2 x 3

noncomputable def hn_alpha3 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1

noncomputable def hn_beta5 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1

noncomputable def hn_beta6 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX0 x 5 + oblX2 x 5 - 1) * oblX6 x 3 - (oblX0 x 3 + oblX2 x 3 - 1) * oblX6 x 5

private lemma hn_alpha0_pos (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) :
    0 < hn_alpha0 x := by
  let T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e5 := T.eval T.t236 5
  rw [T.t236.zero 2 (by decide), T.t236.zero 6 (by decide)] at e5
  have hf1 : T.t236.f (x 1) < 0 := F.neg 7 1 (by decide)
  have hf5 : T.t236.f (x 5) < 0 := F.neg 7 5 (by decide)
  have hf0 : T.t236.f (x 0) < 0 := F.neg 7 0 (by decide)
  -- `T.eval T.t236 3` relates `f(x 0)` to `f(x 1)` via `omega3`:
  have e3 := T.eval T.t236 3
  rw [T.t236.zero 3 (by decide), T.t236.zero 2 (by decide), T.t236.zero 6 (by decide)] at e3
  have h3_zero : T.t236.f (x 1) * (1 - oblX0 x 3 - oblX2 x 3 - oblX6 x 3) +
      oblX0 x 3 * T.t236.f (x 0) = 0 := by linarith [e3]
  have h0_rel : oblX0 x 3 * (T.t236.f (x 0) - (1 + omega3 x) * T.t236.f (x 1)) = 0 := by
    linear_combination h3_zero + T.t236.f (x 1) * T.eq3
  have hf0_eq : T.t236.f (x 0) = (1 + omega3 x) * T.t236.f (x 1) := by
    rcases mul_eq_zero.1 h0_rel with h | h
    · linarith
    · exact sub_eq_zero.1 h
  rw [hf0_eq] at e5
  have h5_id : T.t236.f (x 5) =
      T.t236.f (x 1) * (1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5) := by
    linear_combination e5
  have h_ineq : 0 < 1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 := by nlinarith
  have h_mul : 0 < oblX0 x 3 * (1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5) :=
    mul_pos ha3 h_ineq
  have h_eq : hn_alpha0 x =
      oblX0 x 3 * (1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5) := by
    rw [hn_alpha0]; linear_combination oblX0 x 5 * T.eq3
  linarith

private lemma hn_alpha2_pos (F : S0xFac 9 s0x_S24 x) : 0 < hn_alpha2 x := by
  let T := type24OfFac F
  obtain ⟨s, t, hs, ht, _, hq⟩ := lemmaM_quad_decomp F
  have hrep3 : x 3 - x 1 =
      oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have hrep4 : x 4 - x 1 =
      oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; abel
  have hrep5 : x 5 - x 1 =
      oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  have hvec : (oblX0 x 3 - 1 - s * (oblX0 x 4 - 1) - t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      (oblX2 x 3 - s * oblX2 x 4 - t * oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - s * oblX6 x 4 - t * oblX6 x 5) • (x 6 - x 1) = 0 := by
    have hq' : (x 3 - x 1) - (x 0 - x 1) =
        s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) := by
      have e30 : x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) := by abel
      have e40 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      have e50 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      rw [← e30, ← e40, ← e50]; exact hq
    rw [hrep3, hrep4, hrep5] at hq'
    calc
      (oblX0 x 3 - 1 - s * (oblX0 x 4 - 1) - t * (oblX0 x 5 - 1)) • (x 0 - x 1) +
          (oblX2 x 3 - s * oblX2 x 4 - t * oblX2 x 5) • (x 2 - x 1) +
          (oblX6 x 3 - s * oblX6 x 4 - t * oblX6 x 5) • (x 6 - x 1)
          = (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) -
              (x 0 - x 1)) -
            (s • (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) -
                (x 0 - x 1)) +
              t • (oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) -
                (x 0 - x 1))) := by module
      _ = 0 := sub_eq_zero.mpr hq'
  -- Project onto `F.N 5`, `F.N 1`, `F.N 0` to extract the three oblique coordinate relations:
  have ha3_eq : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have h := congrArg (fun v => ⟪F.N 5, v⟫) hvec
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, ← F.hN 5, ← F.hN 5, ← F.hN 5,
      F.zero 5 2 (by decide), F.zero 5 6 (by decide), F.zero 5 1 (by decide)] at h
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have hb3_eq : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    have h := congrArg (fun v => ⟪F.N 1, v⟫) hvec
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, ← F.hN 1, ← F.hN 1, ← F.hN 1,
      F.zero 1 0 (by decide), F.zero 1 6 (by decide), F.zero 1 1 (by decide)] at h
    have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    nlinarith
  have hc3_eq : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    have h := congrArg (fun v => ⟪F.N 0, v⟫) hvec
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, ← F.hN 0, ← F.hN 0, ← F.hN 0,
      F.zero 0 0 (by decide), F.zero 0 2 (by decide), F.zero 0 1 (by decide)] at h
    have hf6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    nlinarith
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e5 := T.eval T.t046 5
  rw [T.t046.zero 0 (by decide), T.t046.zero 6 (by decide)] at e5
  have e4 := T.eval T.t046 4
  rw [T.t046.zero 4 (by decide), T.t046.zero 0 (by decide), T.t046.zero 6 (by decide)] at e4
  have h4_zero : T.t046.f (x 1) * (1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4) +
      oblX2 x 4 * T.t046.f (x 2) = 0 := by linarith [e4]
  have h2_rel : oblX2 x 4 * (T.t046.f (x 2) - (1 + omega4 x) * T.t046.f (x 1)) = 0 := by
    linear_combination h4_zero + T.t046.f (x 1) * T.eq4
  have hf2_eq : T.t046.f (x 2) = (1 + omega4 x) * T.t046.f (x 1) := by
    rcases mul_eq_zero.1 h2_rel with h | h
    · linarith
    · exact sub_eq_zero.1 h
  rw [hf2_eq] at e5
  have hf1 : T.t046.f (x 1) < 0 := F.neg 4 1 (by decide)
  have hf5 : T.t046.f (x 5) < 0 := F.neg 4 5 (by decide)
  have h5_id : T.t046.f (x 5) =
      T.t046.f (x 1) * (1 + omega4 x * oblX2 x 5 - oblX0 x 5 - oblX6 x 5) := by
    linear_combination e5
  have h_ineq : 0 < 1 + omega4 x * oblX2 x 5 - oblX0 x 5 - oblX6 x 5 := by nlinarith
  have h_id : hn_alpha2 x =
      s * oblX2 x 4 * (1 + omega4 x * oblX2 x 5 - oblX0 x 5 - oblX6 x 5) := by
    have ha3_eq' : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
    rw [hn_alpha2, ha3_eq', hb3_eq, hc3_eq]
    linear_combination s * oblX2 x 5 * T.eq4
  rw [h_id]
  exact mul_pos (mul_pos hs hb4) h_ineq

private lemma hn_beta6_pos (F : S0xFac 9 s0x_S24 x) : 0 < hn_beta6 x := by
  let T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e3 := T.eval T.t025 3
  rw [T.t025.zero 0 (by decide), T.t025.zero 2 (by decide)] at e3
  have e5 := T.eval T.t025 5
  rw [T.t025.zero 5 (by decide), T.t025.zero 0 (by decide), T.t025.zero 2 (by decide)] at e5
  have h5_zero : T.t025.f (x 1) * (1 - oblX0 x 5 - oblX2 x 5 - oblX6 x 5) +
      oblX6 x 5 * T.t025.f (x 6) = 0 := by linarith [e5]
  have h6_rel : oblX6 x 5 * (T.t025.f (x 6) - (1 + omega5 x) * T.t025.f (x 1)) = 0 := by
    linear_combination h5_zero + T.t025.f (x 1) * T.eq5
  have hf6_eq : T.t025.f (x 6) = (1 + omega5 x) * T.t025.f (x 1) := by
    rcases mul_eq_zero.1 h6_rel with h | h
    · linarith
    · exact sub_eq_zero.1 h
  rw [hf6_eq] at e3
  have hf1 : T.t025.f (x 1) < 0 := F.neg 2 1 (by decide)
  have hf3 : T.t025.f (x 3) < 0 := F.neg 2 3 (by decide)
  have h3_id : T.t025.f (x 3) =
      T.t025.f (x 1) * (1 + omega5 x * oblX6 x 3 - oblX0 x 3 - oblX2 x 3) := by
    linear_combination e3
  have h_ineq : 0 < 1 + omega5 x * oblX6 x 3 - oblX0 x 3 - oblX2 x 3 := by nlinarith
  have h_id : hn_beta6 x =
      oblX6 x 5 * (1 + omega5 x * oblX6 x 3 - oblX0 x 3 - oblX2 x 3) := by
    rw [hn_beta6]; linear_combination oblX6 x 3 * T.eq5
  rw [h_id]
  exact mul_pos hc5 h_ineq

/-- **Radon partition `{x 0, x 2, x 3}` vs `{x 5, x 6}`:**
every `F : S0xFac 9 s0x_S24 x` with `0 < omega3 x` and `0 < omega5 x` has a strict positive
affine combination of `x 0, x 2, x 3` equal to a strict positive affine combination of `x 5, x 6`. -/
theorem hn_radon_023_56 (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h5 : 0 < omega5 x) :
    0 < hn_alpha0 x ∧ 0 < hn_alpha2 x ∧ 0 < hn_alpha3 x ∧ 0 < hn_beta5 x ∧ 0 < hn_beta6 x ∧
    hn_alpha0 x + hn_alpha2 x + hn_alpha3 x = hn_beta5 x + hn_beta6 x ∧
    hn_alpha0 x • x 0 + hn_alpha2 x • x 2 + hn_alpha3 x • x 3 =
      hn_beta5 x • x 5 + hn_beta6 x • x 6 := by
  let T := type24OfFac F
  have ha0 : 0 < hn_alpha0 x := hn_alpha0_pos F h3
  have ha2 : 0 < hn_alpha2 x := hn_alpha2_pos F
  have ha3 : 0 < hn_alpha3 x := by
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have h5' : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by linarith [T.eq5, mul_pos h5 hc5]
    rw [hn_alpha3]; linarith
  have hb5 : 0 < hn_beta5 x := by
    have ha3' : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have h3' : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3, mul_pos h3 ha3']
    rw [hn_beta5]; linarith
  have hb6 : 0 < hn_beta6 x := hn_beta6_pos F
  have hsum : hn_alpha0 x + hn_alpha2 x + hn_alpha3 x = hn_beta5 x + hn_beta6 x := by
    simp only [hn_alpha0, hn_alpha2, hn_alpha3, hn_beta5, hn_beta6]; ring
  have hrep3 : x 3 = x 1 + oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by
    have := T.rep 3; calc x 3 = x 1 + (x 3 - x 1) := by abel
    _ = _ := by rw [this]; abel
  have hrep5 : x 5 = x 1 + oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    have := T.rep 5; calc x 5 = x 1 + (x 5 - x 1) := by abel
    _ = _ := by rw [this]; abel
  have hvec : hn_alpha0 x • x 0 + hn_alpha2 x • x 2 + hn_alpha3 x • x 3 =
      hn_beta5 x • x 5 + hn_beta6 x • x 6 := by
    rw [hrep3, hrep5]
    simp only [hn_alpha0, hn_alpha2, hn_alpha3, hn_beta5, hn_beta6]
    module
  exact ⟨ha0, ha2, ha3, hb5, hb6, hsum, hvec⟩

/-- **Crown (a) is impossible for EVERY `w : ℝ³`** (not just `E₀`):
`max ⟪x 5, w⟫ ⟪x 6, w⟫ < min ⟪x 0, w⟫ (min ⟪x 2, w⟫ ⟪x 3, w⟫)` contradicts `hn_radon_023_56`. -/
theorem hn_not_crown_a (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h5 : 0 < omega5 x)
    (w : ℝ³) :
    ¬ (max ⟪x 5, w⟫ ⟪x 6, w⟫ < min ⟪x 0, w⟫ (min ⟪x 2, w⟫ ⟪x 3, w⟫)) := by
  intro hlt
  obtain ⟨ha0, ha2, ha3, hb5, hb6, hsum, hvec⟩ := hn_radon_023_56 F h3 h5
  have h0 : max ⟪x 5, w⟫ ⟪x 6, w⟫ < ⟪x 0, w⟫ := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : max ⟪x 5, w⟫ ⟪x 6, w⟫ < ⟪x 2, w⟫ :=
    lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3' : max ⟪x 5, w⟫ ⟪x 6, w⟫ < ⟪x 3, w⟫ :=
    lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have h5' : ⟪x 5, w⟫ ≤ max ⟪x 5, w⟫ ⟪x 6, w⟫ := le_max_left _ _
  have h6' : ⟪x 6, w⟫ ≤ max ⟪x 5, w⟫ ⟪x 6, w⟫ := le_max_right _ _
  have hdot := congrArg (fun v => ⟪v, w⟫) hvec
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have hL : (hn_alpha0 x + hn_alpha2 x + hn_alpha3 x) * max ⟪x 5, w⟫ ⟪x 6, w⟫ <
      hn_alpha0 x * ⟪x 0, w⟫ + hn_alpha2 x * ⟪x 2, w⟫ + hn_alpha3 x * ⟪x 3, w⟫ := by nlinarith
  have hR : hn_beta5 x * ⟪x 5, w⟫ + hn_beta6 x * ⟪x 6, w⟫ ≤
      (hn_beta5 x + hn_beta6 x) * max ⟪x 5, w⟫ ⟪x 6, w⟫ := by nlinarith
  rw [hsum] at hL
  linarith

/-- **Crown (b) is impossible for EVERY `w : ℝ³`** (not just `E₀`):
`max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) < min ⟪x 5, w⟫ ⟪x 6, w⟫` contradicts `hn_radon_023_56`. -/
theorem hn_not_crown_b (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h5 : 0 < omega5 x)
    (w : ℝ³) :
    ¬ (max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) < min ⟪x 5, w⟫ ⟪x 6, w⟫) := by
  intro hlt
  obtain ⟨ha0, ha2, ha3, hb5, hb6, hsum, hvec⟩ := hn_radon_023_56 F h3 h5
  have h0 : ⟪x 0, w⟫ ≤ max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) := le_max_left _ _
  have h2 : ⟪x 2, w⟫ ≤ max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h3' : ⟪x 3, w⟫ ≤ max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h5' : max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) < ⟪x 5, w⟫ :=
    lt_of_lt_of_le hlt (min_le_left _ _)
  have h6' : max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) < ⟪x 6, w⟫ :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  have hdot := congrArg (fun v => ⟪v, w⟫) hvec
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have hL : hn_alpha0 x * ⟪x 0, w⟫ + hn_alpha2 x * ⟪x 2, w⟫ + hn_alpha3 x * ⟪x 3, w⟫ ≤
      (hn_alpha0 x + hn_alpha2 x + hn_alpha3 x) * max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) := by
    nlinarith
  have hR : (hn_beta5 x + hn_beta6 x) * max ⟪x 0, w⟫ (max ⟪x 2, w⟫ ⟪x 3, w⟫) <
      hn_beta5 x * ⟪x 5, w⟫ + hn_beta6 x * ⟪x 6, w⟫ := by nlinarith
  rw [hsum] at hL
  linarith

/-- Joint rational witness where all hypotheses of `hn_radon_023_56`, `hn_not_crown_a`, and
`hn_not_crown_b` hold (`S0xFac 9 s0x_S24 hm_x`, `0 < omega3 hm_x`, `0 < omega5 hm_x`). -/
theorem hn_witness : 0 < omega3 hm_x ∧ 0 < omega5 hm_x :=
  ⟨hm_witness.1.1, hm_witness.1.2.2.1⟩

end Minimality.T24.Cell
