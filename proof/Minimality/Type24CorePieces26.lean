module

public import Minimality.Type24FaceV3
public import Minimality.Type24FaceE0
public import Minimality.Type24CorePieces20

/-!
# Type 24 Core Pieces 26 (Task HL)

Analysis of the `P.t5` germ at `l₂ := F.f 2 (x 1) / F.f 2 (x 6)`,
`w₂ := (1 - l₂) • (x 2 - x 1) + l₂ • (x 6 - x 1)` (the zero of `-φ₂` on `[x 2 - x 1, x 6 - x 1]`):

- **Positive Part (1) (minimal hypotheses):**
  - `p5L2_eq_inv_one_add_omega5`, `p5L2_pos`, `p5L2_lt_one`: from `S0xFac` and `0 < omega5 x`,
    `l₂ = 1 / (1 + omega5 x) ∈ (0, 1)`.
  - `p5W2_neg_N4_pos`: from `S0xFac`, `0 < omega4 x`, `0 < omega5 x`, and `1 < omega4 x * omega5 x`
    (hence `p5W2_neg_N4_pos_of_cbarIn` from `CbarIn x`), `0 < ⟪-F.N 4, w₂⟫`.
  - `p5W2_N6_pos`: from `S0xFac` and `0 < omega5 x`, `0 < ⟪F.N 6, w₂⟫`.
- **Counterexample to `0 < ⟪F.N 3, w₂⟫` (`hl_n3_counterexample`):**
  Even under all V/E pair hypotheses (`CbarIn x`, `H24K.SAT.OB1 x`, `A236E x F`, `1 < oblX2 x 3`,
  `⟪F.N 3, a2u x⟫ ≤ 0`, `FaceV3Crown x F`, `oblX2 y 3 ≤ 1`, `FaceE0Crown y F'`, `A236E y F'`),
  `⟪F.N 3, w₂⟫ < 0` can occur (`hl_n3_x`, `hl_n3_F`).
- **Counterexample to Part (2) (`hl_part2_counterexample`):**
  Even under all V/E pair hypotheses plus `l₂ < 1` and all four facet signs
  (`0 < ⟪F.N 3, w₂⟫`, `0 < ⟪-F.N 4, w₂⟫`, `0 < ⟪F.N 6, w₂⟫`, `0 < ⟪F.N 8, w₂⟫`),
  **both** `Rim5OK` at `w₂` and `¬ Crown_06` at `x 4 - x 3` can fail simultaneously
  (`hl_p2_x`, `hl_p2_F`, which also serves as a joint rational witness).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## Definitions and Part (1) positive facet signs -/

/-- `l₂ := F.f 2 (x 1) / F.f 2 (x 6)`. -/
noncomputable def p5L2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ :=
  F.f 2 (x 1) / F.f 2 (x 6)

/-- `w₂ := (1 - l₂) • (x 2 - x 1) + l₂ • (x 6 - x 1)`, the zero of `-φ₂` on `[x 2 - x 1, x 6 - x 1]`. -/
noncomputable def p5W2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (1 - p5L2 x F) • (x 2 - x 1) + p5L2 x F • (x 6 - x 1)

/-- The `P.t5` germ hypothesis at `w₂`. -/
def P5E2HypHL (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  p5L2 x F < 1 ∧ 0 < ⟪F.N 3, p5W2 x F⟫ ∧ 0 < ⟪-F.N 4, p5W2 x F⟫ ∧
  0 < ⟪F.N 6, p5W2 x F⟫ ∧ 0 < ⟪F.N 8, p5W2 x F⟫ ∧
  Rim5OK ⟪x 0, p5W2 x F⟫ ⟪x 4, p5W2 x F⟫ ⟪x 6, p5W2 x F⟫ ⟪x 2, p5W2 x F⟫ ⟪x 5, p5W2 x F⟫

theorem p5L2_pos (F : S0xFac 9 s0x_S24 x) : 0 < p5L2 x F :=
  div_pos_of_neg_of_neg (F.neg 2 1 (by decide)) (F.neg 2 6 (by decide))

private lemma f2_x6_eq (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
  let T := type24OfFac F
  have e := T.eval T.t025 6
  rw [T.t025.zero 2 (by decide)] at e
  have e5 := T.eval T.t025 5
  rw [T.t025.zero 5 (by decide), T.t025.zero 0 (by decide), T.t025.zero 2 (by decide)] at e5
  have h1 := F.neg 2 1 (by decide)
  have h5 := T.X6_pos (v := 5) (by decide)
  have eq5 := T.eq5
  have h5_zero : T.t025.f (x 1) * (1 - oblX0 x 5 - oblX2 x 5 - oblX6 x 5) + oblX6 x 5 * T.t025.f (x 6) = 0 := by
    have : T.t025.f (x 5) = 0 := T.t025.zero 5 (by decide)
    linarith [e5]
  have : oblX6 x 5 * (T.t025.f (x 6) - (1 + omega5 x) * T.t025.f (x 1)) = 0 := by
    linear_combination h5_zero + T.t025.f (x 1) * eq5
  rcases mul_eq_zero.1 this with h6 | h6
  · linarith
  · exact sub_eq_zero.1 h6

theorem p5L2_eq_inv_one_add_omega5 (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) :
    p5L2 x F = 1 / (1 + omega5 x) := by
  have hf1 : F.f 2 (x 1) ≠ 0 := (F.neg 2 1 (by decide)).ne
  have h15 : 1 + omega5 x ≠ 0 := by linarith
  rw [p5L2, f2_x6_eq F]
  field_simp

theorem p5L2_lt_one (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) : p5L2 x F < 1 := by
  rw [p5L2_eq_inv_one_add_omega5 F h5, div_lt_one (by linarith)]
  linarith

theorem p5W2_neg_N4_pos (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) (h5 : 0 < omega5 x)
    (h45 : 1 < omega4 x * omega5 x) : 0 < ⟪-F.N 4, p5W2 x F⟫ := by
  let T := type24OfFac F
  have e4 := T.eval T.t046 4
  rw [T.t046.zero 4 (by decide), T.t046.zero 0 (by decide), T.t046.zero 6 (by decide)] at e4
  have h1neg : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have eq4 := T.eq4
  have h4_zero : T.t046.f (x 1) * (1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4) + oblX2 x 4 * T.t046.f (x 2) = 0 := by
    have : T.t046.f (x 4) = 0 := T.t046.zero 4 (by decide)
    linarith [e4]
  have hx2 : oblX2 x 4 * (T.t046.f (x 2) - (1 + omega4 x) * T.t046.f (x 1)) = 0 := by
    linear_combination h4_zero + T.t046.f (x 1) * eq4
  have hx2_eq : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by
    rcases mul_eq_zero.1 hx2 with h | h
    · exfalso; linarith [T.X2_pos (v := 4) (by decide)]
    · have h2f : F.f 4 (x 2) = T.t046.f (x 2) := rfl
      have h1f : F.f 4 (x 1) = T.t046.f (x 1) := rfl
      rw [h2f, h1f]; linarith
  have hn4_21 : ⟪F.N 4, x 2 - x 1⟫ = omega4 x * F.f 4 (x 1) := by
    rw [← F.hN 4 (x 2) (x 1), hx2_eq]; ring
  have hn4_61 : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
    rw [← F.hN 4 (x 6) (x 1), F.zero 4 6 (by decide)]; ring
  have hl2 : p5L2 x F = 1 / (1 + omega5 x) := p5L2_eq_inv_one_add_omega5 F h5
  have h15 : 0 < 1 + omega5 x := by linarith
  rw [inner_neg_left, p5W2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hn4_21, hn4_61, hl2]
  have h_id : -((1 - 1 / (1 + omega5 x)) * (omega4 x * F.f 4 (x 1)) +
      1 / (1 + omega5 x) * (-F.f 4 (x 1))) =
      ((omega4 x * omega5 x - 1) * (-F.f 4 (x 1))) / (1 + omega5 x) := by
    field_simp; ring
  rw [h_id]
  exact div_pos (mul_pos (by linarith) (by linarith)) h15

theorem p5W2_neg_N4_pos_of_cbarIn (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪-F.N 4, p5W2 x F⟫ := by
  have h3 := hC.1
  have h4 := hC.2.1
  have h5 := hC.2.2.1
  have hd : 0 ≤ Delta24 x := hC.2.2.2
  have h45 : 1 < omega4 x * omega5 x := by
    rw [Delta24] at hd
    nlinarith
  exact p5W2_neg_N4_pos F h4 h5 h45

theorem p5W2_N6_pos (F : S0xFac 9 s0x_S24 x) (h5 : 0 < omega5 x) :
    0 < ⟪F.N 6, p5W2 x F⟫ := by
  let T := type24OfFac F
  have h0neg : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have hx0_5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hx6_5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have eq5 : oblX0 x 5 + oblX2 x 5 - omega5 x * oblX6 x 5 = 1 := T.eq5
  have hrep : x 5 - x 1 =
      oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  have e5 := congrArg (fun v => ⟪F.N 6, v⟫) hrep
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 6] at e5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have h_rel : oblX6 x 5 * F.f 6 (x 6) =
      -oblX0 x 5 * F.f 6 (x 0) + (1 + omega5 x) * oblX6 x 5 * F.f 6 (x 1) := by
    linear_combination -e5 + F.f 6 (x 1) * eq5
  have hn6_21 : ⟪F.N 6, x 2 - x 1⟫ = -F.f 6 (x 1) := by
    rw [← F.hN 6 (x 2) (x 1), F.zero 6 2 (by decide)]; ring
  have hn6_61 : ⟪F.N 6, x 6 - x 1⟫ = F.f 6 (x 6) - F.f 6 (x 1) := by
    rw [← F.hN 6 (x 6) (x 1)]
  have hl2 : p5L2 x F = 1 / (1 + omega5 x) := p5L2_eq_inv_one_add_omega5 F h5
  have h15 : 0 < 1 + omega5 x := by linarith
  have hden : 0 < (1 + omega5 x) * oblX6 x 5 := mul_pos h15 hx6_5
  rw [p5W2, inner_add_right, real_inner_smul_right, real_inner_smul_right, hn6_21, hn6_61, hl2]
  have h_id : (1 - 1 / (1 + omega5 x)) * (-F.f 6 (x 1)) +
      1 / (1 + omega5 x) * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (oblX0 x 5 * (-F.f 6 (x 0))) / ((1 + omega5 x) * oblX6 x 5) := by
    field_simp
    linear_combination h_rel
  rw [h_id]
  exact div_pos (mul_pos hx0_5 (by linarith)) hden

/-! ## Generic helpers for rational counterexamples -/

private lemma hl_not_segLet_of_both_le {k : ℕ} (F : S0xFac 9 s0x_S24 x) (P : Fin k → ℝ³)
    (i : Fin 4 ⊕ Fin k)
    (h0 : ⟪Sum.elim (a236Fac F) P i, x 3 - x 2⟫ ≤ 0)
    (h1 : ⟪Sum.elim (a236Fac F) P i, x 6 - x 2⟫ ≤ 0) :
    ¬ A236Piece F P := by
  intro hseg
  rcases hseg.1 i with h | h <;> linarith

private lemma hl_not_segLet_of_cross {k : ℕ} (F : S0xFac 9 s0x_S24 x) (P : Fin k → ℝ³)
    (i j : Fin 4 ⊕ Fin k)
    (hi0 : ⟪Sum.elim (a236Fac F) P i, x 3 - x 2⟫ ≤ 0)
    (hj1 : ⟪Sum.elim (a236Fac F) P j, x 6 - x 2⟫ ≤ 0)
    (hi1 : 0 < ⟪Sum.elim (a236Fac F) P i, x 6 - x 2⟫)
    (hj0 : 0 < ⟪Sum.elim (a236Fac F) P j, x 3 - x 2⟫)
    (hcr : 0 ≤ ⟪Sum.elim (a236Fac F) P i, x 3 - x 2⟫ *
               ⟪Sum.elim (a236Fac F) P j, x 6 - x 2⟫ -
               ⟪Sum.elim (a236Fac F) P i, x 6 - x 2⟫ *
               ⟪Sum.elim (a236Fac F) P j, x 3 - x 2⟫) :
    ¬ A236Piece F P := by
  intro hseg
  have := hseg.2 i j hi0 hj1 hi1 hj0
  linarith

/-! ## Counterexample 1: `0 < ⟪F.N 3, p5W2 x F⟫` fails on a V/E pair -/

noncomputable def hl_n3_x : Fin 7 → ℝ³ := ![
  !₂[20, 0, 0],
  !₂[0, 0, 0],
  !₂[-10, 90, 0],
  !₂[11, 242, 19],
  !₂[35, 5, 40],
  !₂[13, 161, 10],
  !₂[-10, -10, 100]
]

noncomputable def hl_n3_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -10, -1],
  !₂[3, 1, -14],
  !₂[639, 43, -245],
  !₂[1, -3, 0],
  !₂[-9, -1, -1],
  !₂[171, 227, -2005],
  !₂[-57, 7, 7],
  !₂[309, 53, 245]
]

noncomputable def hl_n3_F : S0xFac 9 s0x_S24 hl_n3_x where
  f t p := ⟪hl_n3_N t, p⟫ + (![0, 0, -60, -12780, -20, 0, -18720, -1200, -20880] : Fin 9 → ℝ) t
  N := hl_n3_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hl_n3_det24 : det24 hl_n3_x = 180000 := by
  simp [det24, vol3, hl_n3_x]; norm_num

private lemma hl_n3_obl3 :
    oblX0 hl_n3_x 3 = 2 ∧ oblX2 hl_n3_x 3 = 271/100 ∧ oblX6 hl_n3_x 3 = 19/100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_det24]; simp [vol3, hl_n3_x]; norm_num)

private lemma hl_n3_obl4 :
    oblX0 hl_n3_x 4 = 2 ∧ oblX2 hl_n3_x 4 = 1/10 ∧ oblX6 hl_n3_x 4 = 2/5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_det24]; simp [vol3, hl_n3_x]; norm_num)

private lemma hl_n3_obl5 :
    oblX0 hl_n3_x 5 = 8/5 ∧ oblX2 hl_n3_x 5 = 9/5 ∧ oblX6 hl_n3_x 5 = 1/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_det24]; simp [vol3, hl_n3_x]; norm_num)

private lemma hl_n3_omega :
    omega3 hl_n3_x = 19/20 ∧ omega4 hl_n3_x = 14 ∧ omega5 hl_n3_x = 24 := by
  simp only [omega3, omega4, omega5, hl_n3_obl3.1, hl_n3_obl3.2.1, hl_n3_obl3.2.2,
    hl_n3_obl4.1, hl_n3_obl4.2.1, hl_n3_obl4.2.2, hl_n3_obl5.1, hl_n3_obl5.2.1, hl_n3_obl5.2.2]
  norm_num

private lemma hl_n3_twin_det24 : det24 (hl_n3_x ∘ Sym.pi24) = -180000 := by
  simp [det24, vol3, Sym.pi24, hl_n3_x]; norm_num

private lemma hl_n3_twin_obl3 :
    oblX0 (hl_n3_x ∘ Sym.pi24) 3 = 2 ∧ oblX2 (hl_n3_x ∘ Sym.pi24) 3 = 19/100 ∧
    oblX6 (hl_n3_x ∘ Sym.pi24) 3 = 271/100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_twin_det24]; simp [vol3, Sym.pi24, hl_n3_x]; norm_num)

private lemma hl_n3_twin_obl4 :
    oblX0 (hl_n3_x ∘ Sym.pi24) 4 = 8/5 ∧ oblX2 (hl_n3_x ∘ Sym.pi24) 4 = 1/10 ∧
    oblX6 (hl_n3_x ∘ Sym.pi24) 4 = 9/5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_twin_det24]; simp [vol3, Sym.pi24, hl_n3_x]; norm_num)

private lemma hl_n3_twin_obl5 :
    oblX0 (hl_n3_x ∘ Sym.pi24) 5 = 2 ∧ oblX2 (hl_n3_x ∘ Sym.pi24) 5 = 2/5 ∧
    oblX6 (hl_n3_x ∘ Sym.pi24) 5 = 1/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_n3_twin_det24]; simp [vol3, Sym.pi24, hl_n3_x]; norm_num)

private lemma hl_n3_twin_omega :
    omega3 (hl_n3_x ∘ Sym.pi24) = 19/20 ∧
    omega4 (hl_n3_x ∘ Sym.pi24) = 24 ∧
    omega5 (hl_n3_x ∘ Sym.pi24) = 14 := by
  simp only [omega3, omega4, omega5, hl_n3_twin_obl3.1, hl_n3_twin_obl3.2.1, hl_n3_twin_obl3.2.2,
    hl_n3_twin_obl4.1, hl_n3_twin_obl4.2.1, hl_n3_twin_obl4.2.2,
    hl_n3_twin_obl5.1, hl_n3_twin_obl5.2.1, hl_n3_twin_obl5.2.2]
  norm_num

private lemma hl_n3_twin_t0 :
    t0_nB (hl_n3_x ∘ Sym.pi24) = -87/50 ∧ t0_nC (hl_n3_x ∘ Sym.pi24) = -7/50 := by
  simp only [t0_nB, t0_nC, hl_n3_twin_obl4.1, hl_n3_twin_obl4.2.1, hl_n3_twin_obl4.2.2,
    hl_n3_twin_obl5.1, hl_n3_twin_obl5.2.1, hl_n3_twin_obl5.2.2]
  norm_num

private lemma hl_n3_a236E : A236E hl_n3_x hl_n3_F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hl_not_segLet_of_both_le hl_n3_F _ (Sum.inr 0) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_cross hl_n3_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · apply hl_not_segLet_of_cross hl_n3_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · apply hl_not_segLet_of_cross hl_n3_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · apply hl_not_segLet_of_both_le hl_n3_F _ (Sum.inr 1) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · apply hl_not_segLet_of_cross hl_n3_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hl_n3_twin_a236E : A236E (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 1) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_n3_F) _ (Sum.inr 0) <;>
      (dsimp only [Sum.elim, Matrix.cons_val_zero]
       rw [inner_a236Q]
       simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
         det24, vol3, Split.det3, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hl_n3_faceV3Crown : FaceV3Crown hl_n3_x hl_n3_F := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h4, _⟩
    have : ⟪hl_n3_F.N 4, a2v3 hl_n3_x hl_n3_F⟫ < 0 := by
      rw [a2v3, a236Seg, l3]
      simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨h4, _⟩
    have : ⟪hl_n3_F.N 4, hl_n3_x 3 - hl_n3_x 2⟫ < 0 := by
      simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨h4, _⟩
    have : ⟪hl_n3_F.N 4, hl_n3_x 3 - hl_n3_x 2⟫ < 0 := by
      simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨_, hrim⟩
    have h04 : ⟪hl_n3_x 0, hl_n3_x 3 - hl_n3_x 2⟫ < ⟪hl_n3_x 4, hl_n3_x 3 - hl_n3_x 2⟫ := by
      simp [hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h64 : ⟪hl_n3_x 6, hl_n3_x 3 - hl_n3_x 2⟫ < ⟪hl_n3_x 4, hl_n3_x 3 - hl_n3_x 2⟫ := by
      simp [hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h62 : ⟪hl_n3_x 6, hl_n3_x 3 - hl_n3_x 2⟫ < ⟪hl_n3_x 2, hl_n3_x 3 - hl_n3_x 2⟫ := by
      simp [hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h05 : ⟪hl_n3_x 0, hl_n3_x 3 - hl_n3_x 2⟫ < ⟪hl_n3_x 5, hl_n3_x 3 - hl_n3_x 2⟫ := by
      simp [hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    exact hrim.2.2.2.2.2.1 ⟨h04, h64, h62, h05⟩
  · intro ⟨_, h4v3, _⟩
    have : ⟪hl_n3_F.N 4, a2v3 hl_n3_x hl_n3_F⟫ < 0 := by
      rw [a2v3, a236Seg, l3]
      simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith

private lemma hl_n3_faceE0Crown : FaceE0Crown (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · right; simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; try rw [inner_a236Q]; simp [det24, vol3, Split.det3, Sym.pi24, hl_n3_x]; try norm_num
  · intro hcp
    have h05 : ⟪(hl_n3_x ∘ Sym.pi24) 0, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 5, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_n3_twin_omega.1]
      simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
    have h25 : ⟪(hl_n3_x ∘ Sym.pi24) 2, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 5, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_n3_twin_omega.1]
      simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
    have h26 : ⟪(hl_n3_x ∘ Sym.pi24) 2, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 6, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_n3_twin_omega.1]
      simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
    have h06 : ⟪(hl_n3_x ∘ Sym.pi24) 0, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 6, cp_wL (hl_n3_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_n3_twin_omega.1]
      simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
    exact hcp.2.2.2.2.1 ⟨h05, h25, h26, h06⟩
  · intro hcp
    have h05 : ⟪(hl_n3_x ∘ Sym.pi24) 0, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 5, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h25 : ⟪(hl_n3_x ∘ Sym.pi24) 2, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 5, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h26 : ⟪(hl_n3_x ∘ Sym.pi24) 2, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 6, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h06 : ⟪(hl_n3_x ∘ Sym.pi24) 0, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ <
        ⟪(hl_n3_x ∘ Sym.pi24) 6, cpw4 (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_n3_F, hl_n3_N, hl_n3_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    exact hcp.2.2.2.2.2.2.2.1 ⟨h05, h25, h26, h06⟩
  · intro hP1Z
    have h062 : ⟪(hl_n3_x ∘ Sym.pi24) 0 - (hl_n3_x ∘ Sym.pi24) 1,
        (hl_n3_x ∘ Sym.pi24) 2 - (hl_n3_x ∘ Sym.pi24) 1⟫ ≤
        ⟪(hl_n3_x ∘ Sym.pi24) 0 - (hl_n3_x ∘ Sym.pi24) 1,
        (hl_n3_x ∘ Sym.pi24) 6 - (hl_n3_x ∘ Sym.pi24) 1⟫ := by
      simp [Sym.pi24, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
    linarith [hP1Z.2.2.1]
  · intro hCW
    have hC := hCW.2.2.1
    rw [hl_n3_twin_t0.2] at hC
    norm_num at hC
  · intro hPW
    have hB := hPW.2.2.1
    rw [hl_n3_twin_t0.1] at hB
    norm_num at hB

/-- Counterexample to `0 < ⟪F.N 3, p5W2 x F⟫` under all V/E pair hypotheses. -/
theorem hl_n3_counterexample :
    CbarIn hl_n3_x ∧ H24K.SAT.OB1 hl_n3_x ∧ A236E hl_n3_x hl_n3_F ∧
    1 < oblX2 hl_n3_x 3 ∧ ⟪hl_n3_F.N 3, a2u hl_n3_x⟫ ≤ 0 ∧ FaceV3Crown hl_n3_x hl_n3_F ∧
    oblX2 (hl_n3_x ∘ Sym.pi24) 3 ≤ 1 ∧ FaceE0Crown (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) ∧
    A236E (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) ∧
    ⟪hl_n3_F.N 3, p5W2 hl_n3_x hl_n3_F⟫ < 0 := by
  have hCb : CbarIn hl_n3_x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hl_n3_omega.1]; norm_num
    · rw [hl_n3_omega.2.1]; norm_num
    · rw [hl_n3_omega.2.2]; norm_num
    · rw [Delta24, hl_n3_omega.1, hl_n3_omega.2.1, hl_n3_omega.2.2]; norm_num
  have hOB1 : H24K.SAT.OB1 hl_n3_x := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hb3 : 1 < oblX2 hl_n3_x 3 := by rw [hl_n3_obl3.2.1]; norm_num
  have ha2u : ⟪hl_n3_F.N 3, a2u hl_n3_x⟫ ≤ 0 := by
    rw [a2u, hl_n3_omega.1]
    simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc3 : oblX2 (hl_n3_x ∘ Sym.pi24) 3 ≤ 1 := by
    rw [hl_n3_twin_obl3.2.1]; norm_num
  have hl2 : p5L2 hl_n3_x hl_n3_F = 1 / 25 := by
    rw [p5L2_eq_inv_one_add_omega5 hl_n3_F (by rw [hl_n3_omega.2.2]; norm_num), hl_n3_omega.2.2]
    norm_num
  have hw2 : ⟪hl_n3_F.N 3, p5W2 hl_n3_x hl_n3_F⟫ < 0 := by
    rw [p5W2, hl2]
    simp [hl_n3_F, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  exact ⟨hCb, hOB1, hl_n3_a236E, hb3, ha2u, hl_n3_faceV3Crown, hc3, hl_n3_faceE0Crown,
    hl_n3_twin_a236E, hw2⟩

/-! ## Counterexample 2: Part (2) fails even when `P5E2HypHL` facet signs hold -/

noncomputable def hl_p2_x : Fin 7 → ℝ³ := ![
  !₂[600, 0, 0],
  !₂[0, 0, 0],
  !₂[-400, 1200, 0],
  !₂[-629, 1581, 364],
  !₂[-415, 795, 2100],
  !₂[-425, 1365, 140],
  !₂[-650, -750, 1400]
]

noncomputable def hl_p2_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -28, -15],
  !₂[168, 140, -135],
  !₂[13776, 10052, 2853],
  !₂[2688, -1204, 1755],
  !₂[-42, -14, -27],
  !₂[-336, 1148, -1413],
  !₂[-888, -164, -387],
  !₂[-23088, 1844, 3681]
]

noncomputable def hl_p2_F : S0xFac 9 s0x_S24 hl_p2_x where
  f t p := ⟪hl_p2_N t, p⟫ + (![0, 0, -100800, -8265600, -1612800, 0, -1512000, -158400, -18777600] : Fin 9 → ℝ) t
  N := hl_p2_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hl_p2_det24 : det24 hl_p2_x = 1008000000 := by
  simp [det24, vol3, hl_p2_x]; norm_num

private lemma hl_p2_obl3 :
    oblX0 hl_p2_x 3 = 22/100 ∧ oblX2 hl_p2_x 3 = 148/100 ∧ oblX6 hl_p2_x 3 = 26/100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_det24]; simp [vol3, hl_p2_x]; norm_num)

private lemma hl_p2_obl4 :
    oblX0 hl_p2_x 4 = 2 ∧ oblX2 hl_p2_x 4 = 16/10 ∧ oblX6 hl_p2_x 4 = 15/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_det24]; simp [vol3, hl_p2_x]; norm_num)

private lemma hl_p2_obl5 :
    oblX0 hl_p2_x 5 = 2/10 ∧ oblX2 hl_p2_x 5 = 12/10 ∧ oblX6 hl_p2_x 5 = 1/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_det24]; simp [vol3, hl_p2_x]; norm_num)

private lemma hl_p2_omega :
    omega3 hl_p2_x = 37/11 ∧ omega4 hl_p2_x = 25/16 ∧ omega5 hl_p2_x = 4 := by
  simp only [omega3, omega4, omega5, hl_p2_obl3.1, hl_p2_obl3.2.1, hl_p2_obl3.2.2,
    hl_p2_obl4.1, hl_p2_obl4.2.1, hl_p2_obl4.2.2, hl_p2_obl5.1, hl_p2_obl5.2.1, hl_p2_obl5.2.2]
  norm_num

private lemma hl_p2_twin_det24 : det24 (hl_p2_x ∘ Sym.pi24) = -1008000000 := by
  simp [det24, vol3, Sym.pi24, hl_p2_x]; norm_num

private lemma hl_p2_twin_obl3 :
    oblX0 (hl_p2_x ∘ Sym.pi24) 3 = 22/100 ∧ oblX2 (hl_p2_x ∘ Sym.pi24) 3 = 26/100 ∧
    oblX6 (hl_p2_x ∘ Sym.pi24) 3 = 148/100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_twin_det24]; simp [vol3, Sym.pi24, hl_p2_x]; norm_num)

private lemma hl_p2_twin_obl4 :
    oblX0 (hl_p2_x ∘ Sym.pi24) 4 = 2/10 ∧ oblX2 (hl_p2_x ∘ Sym.pi24) 4 = 1/10 ∧
    oblX6 (hl_p2_x ∘ Sym.pi24) 4 = 12/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_twin_det24]; simp [vol3, Sym.pi24, hl_p2_x]; norm_num)

private lemma hl_p2_twin_obl5 :
    oblX0 (hl_p2_x ∘ Sym.pi24) 5 = 2 ∧ oblX2 (hl_p2_x ∘ Sym.pi24) 5 = 15/10 ∧
    oblX6 (hl_p2_x ∘ Sym.pi24) 5 = 16/10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ((first | rw [oblX0] | rw [oblX2] | rw [oblX6])
     rw [hl_p2_twin_det24]; simp [vol3, Sym.pi24, hl_p2_x]; norm_num)

private lemma hl_p2_twin_omega :
    omega3 (hl_p2_x ∘ Sym.pi24) = 37/11 ∧
    omega4 (hl_p2_x ∘ Sym.pi24) = 4 ∧
    omega5 (hl_p2_x ∘ Sym.pi24) = 25/16 := by
  simp only [omega3, omega4, omega5, hl_p2_twin_obl3.1, hl_p2_twin_obl3.2.1, hl_p2_twin_obl3.2.2,
    hl_p2_twin_obl4.1, hl_p2_twin_obl4.2.1, hl_p2_twin_obl4.2.2,
    hl_p2_twin_obl5.1, hl_p2_twin_obl5.2.1, hl_p2_twin_obl5.2.2]
  norm_num

private lemma hl_p2_twin_t0 :
    t0_nB (hl_p2_x ∘ Sym.pi24) = -62/25 ∧ t0_nC (hl_p2_x ∘ Sym.pi24) = 13/10 := by
  simp only [t0_nB, t0_nC, hl_p2_twin_obl4.1, hl_p2_twin_obl4.2.1, hl_p2_twin_obl4.2.2,
    hl_p2_twin_obl5.1, hl_p2_twin_obl5.2.1, hl_p2_twin_obl5.2.2]
  norm_num

private lemma hl_p2_a236E : A236E hl_p2_x hl_p2_F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hl_not_segLet_of_cross hl_p2_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_cross hl_p2_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_cross hl_p2_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_cross hl_p2_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le hl_p2_F _ (Sum.inr 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_cross hl_p2_F _ (Sum.inl 0) (Sum.inl 1) <;>
      (simp [a236Fac, hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma hl_p2_twin_a236E : A236E (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 1) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 0) <;>
      (simp [a236Fac, Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  · apply hl_not_segLet_of_both_le (Sym.sym24 hl_p2_F) _ (Sum.inr 0) <;>
      (dsimp only [Sum.elim, Matrix.cons_val_zero]
       rw [inner_a236Q]
       simp [Sym.pi24, hl_p2_x, det24, vol3, Split.det3]; try norm_num)

private lemma hl_p2_faceV3Crown : FaceV3Crown hl_p2_x hl_p2_F := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h4, _⟩
    have : ⟪hl_p2_F.N 4, a2v3 hl_p2_x hl_p2_F⟫ < 0 := by
      rw [a2v3, a236Seg, l3]
      simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨h4, _⟩
    have : ⟪hl_p2_F.N 4, hl_p2_x 3 - hl_p2_x 2⟫ < 0 := by
      simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨h4, _⟩
    have : ⟪hl_p2_F.N 4, hl_p2_x 3 - hl_p2_x 2⟫ < 0 := by
      simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith
  · intro ⟨_, hrim⟩
    have h04 : ⟪hl_p2_x 0, hl_p2_x 3 - hl_p2_x 2⟫ < ⟪hl_p2_x 4, hl_p2_x 3 - hl_p2_x 2⟫ := by
      simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h64 : ⟪hl_p2_x 6, hl_p2_x 3 - hl_p2_x 2⟫ < ⟪hl_p2_x 4, hl_p2_x 3 - hl_p2_x 2⟫ := by
      simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h62 : ⟪hl_p2_x 6, hl_p2_x 3 - hl_p2_x 2⟫ < ⟪hl_p2_x 2, hl_p2_x 3 - hl_p2_x 2⟫ := by
      simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h05 : ⟪hl_p2_x 0, hl_p2_x 3 - hl_p2_x 2⟫ < ⟪hl_p2_x 5, hl_p2_x 3 - hl_p2_x 2⟫ := by
      simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    exact hrim.2.2.2.2.2.1 ⟨h04, h64, h62, h05⟩
  · intro ⟨_, h4v3, _⟩
    have : ⟪hl_p2_F.N 4, a2v3 hl_p2_x hl_p2_F⟫ < 0 := by
      rw [a2v3, a236Seg, l3]
      simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith

private lemma hl_p2_faceE0Crown : FaceE0Crown (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · right; simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  · left; try rw [inner_a236Q]; simp [det24, vol3, Split.det3, Sym.pi24, hl_p2_x]; try norm_num
  · intro hcp
    have h05 : ⟪(hl_p2_x ∘ Sym.pi24) 0, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_p2_twin_omega.1]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h25 : ⟪(hl_p2_x ∘ Sym.pi24) 2, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_p2_twin_omega.1]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h26 : ⟪(hl_p2_x ∘ Sym.pi24) 2, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 6, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_p2_twin_omega.1]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h06 : ⟪(hl_p2_x ∘ Sym.pi24) 0, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 6, cp_wL (hl_p2_x ∘ Sym.pi24)⟫ := by
      rw [cp_wL, hl_p2_twin_omega.1]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    exact hcp.2.2.2.2.1 ⟨h05, h25, h26, h06⟩
  · intro ⟨_, _, _, hcp⟩
    have h05 : ⟪(hl_p2_x ∘ Sym.pi24) 0, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h25 : ⟪(hl_p2_x ∘ Sym.pi24) 2, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h26 : ⟪(hl_p2_x ∘ Sym.pi24) 2, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 6, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    have h06 : ⟪(hl_p2_x ∘ Sym.pi24) 0, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 6, cpw4 (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F)⟫ := by
      rw [cpw4, lW4]; simp [Sym.sym24, Sym.sig24, Sym.pi24, hl_p2_F, hl_p2_N, hl_p2_x,
        PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    exact hcp.2.2.2.2.1 ⟨h05, h25, h26, h06⟩
  · intro hP1Z
    have h062 : ⟪(hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1,
        (hl_p2_x ∘ Sym.pi24) 2 - (hl_p2_x ∘ Sym.pi24) 1⟫ ≤
        ⟪(hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1,
        (hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1⟫ := by
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    linarith [hP1Z.2.2.1]
  · intro ⟨_, _, _, l, hl0, hl1, _, hn8, hrim⟩
    rw [hl_p2_twin_omega.2.2] at hl0
    rw [hl_p2_twin_omega.1] at hl1
    have hlo : (16 : ℝ) / 41 < l := by linarith
    have hhi : l < 37 / 48 := by linarith
    have hz05 : ⟪(hl_p2_x ∘ Sym.pi24) 0,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; nlinarith
    have hz25 : ⟪(hl_p2_x ∘ Sym.pi24) 2,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 5,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; nlinarith
    have hz23 : ⟪(hl_p2_x ∘ Sym.pi24) 2,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 3,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; nlinarith
    have hz06 : ⟪(hl_p2_x ∘ Sym.pi24) 0,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ <
        ⟪(hl_p2_x ∘ Sym.pi24) 6,
        (1 - l) • ((hl_p2_x ∘ Sym.pi24) 0 - (hl_p2_x ∘ Sym.pi24) 1) +
          l • ((hl_p2_x ∘ Sym.pi24) 6 - (hl_p2_x ∘ Sym.pi24) 1)⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
      simp [Sym.pi24, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; nlinarith
    exact hrim.2.2.2.2.2.1 ⟨hz05, hz25, hz23, hz06⟩
  · intro hPW
    have hB := hPW.2.2.1
    rw [hl_p2_twin_t0.1] at hB
    norm_num at hB

private lemma hl_p2_not_rim (hl2 : p5L2 hl_p2_x hl_p2_F = 1 / 5) :
    ¬ Rim5OK ⟪hl_p2_x 0, p5W2 hl_p2_x hl_p2_F⟫ ⟪hl_p2_x 4, p5W2 hl_p2_x hl_p2_F⟫
      ⟪hl_p2_x 6, p5W2 hl_p2_x hl_p2_F⟫ ⟪hl_p2_x 2, p5W2 hl_p2_x hl_p2_F⟫
      ⟪hl_p2_x 5, p5W2 hl_p2_x hl_p2_F⟫ := by
  intro hrim
  have h04 : ⟪hl_p2_x 0, p5W2 hl_p2_x hl_p2_F⟫ < ⟪hl_p2_x 4, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]; simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h64 : ⟪hl_p2_x 6, p5W2 hl_p2_x hl_p2_F⟫ < ⟪hl_p2_x 4, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]; simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h62 : ⟪hl_p2_x 6, p5W2 hl_p2_x hl_p2_F⟫ < ⟪hl_p2_x 2, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]; simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have h05 : ⟪hl_p2_x 0, p5W2 hl_p2_x hl_p2_F⟫ < ⟪hl_p2_x 5, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]; simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  exact hrim.2.2.2.2.2.1 ⟨h04, h64, h62, h05⟩

/-- Counterexample to Task HL Part (2) (even with `p5L2 < 1` and all four facet signs holding):
all V/E pair hypotheses hold, `p5L2 < 1` and all four facet signs at `w₂` hold,
yet `Rim5OK` at `w₂` fails AND `oblX2 x 3 < oblX2 x 4` (so the `cell0164` shape fails). -/
theorem hl_part2_counterexample :
    CbarIn hl_p2_x ∧ H24K.SAT.OB1 hl_p2_x ∧ A236E hl_p2_x hl_p2_F ∧
    1 < oblX2 hl_p2_x 3 ∧ ⟪hl_p2_F.N 3, a2u hl_p2_x⟫ ≤ 0 ∧ FaceV3Crown hl_p2_x hl_p2_F ∧
    oblX2 (hl_p2_x ∘ Sym.pi24) 3 ≤ 1 ∧ FaceE0Crown (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) ∧
    A236E (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) ∧
    p5L2 hl_p2_x hl_p2_F < 1 ∧ 0 < ⟪hl_p2_F.N 3, p5W2 hl_p2_x hl_p2_F⟫ ∧
    0 < ⟪-hl_p2_F.N 4, p5W2 hl_p2_x hl_p2_F⟫ ∧ 0 < ⟪hl_p2_F.N 6, p5W2 hl_p2_x hl_p2_F⟫ ∧
    0 < ⟪hl_p2_F.N 8, p5W2 hl_p2_x hl_p2_F⟫ ∧
    ¬ Rim5OK ⟪hl_p2_x 0, p5W2 hl_p2_x hl_p2_F⟫ ⟪hl_p2_x 4, p5W2 hl_p2_x hl_p2_F⟫
      ⟪hl_p2_x 6, p5W2 hl_p2_x hl_p2_F⟫ ⟪hl_p2_x 2, p5W2 hl_p2_x hl_p2_F⟫
      ⟪hl_p2_x 5, p5W2 hl_p2_x hl_p2_F⟫ ∧
    oblX2 hl_p2_x 3 < oblX2 hl_p2_x 4 := by
  have hCb : CbarIn hl_p2_x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hl_p2_omega.1]; norm_num
    · rw [hl_p2_omega.2.1]; norm_num
    · rw [hl_p2_omega.2.2]; norm_num
    · rw [Delta24, hl_p2_omega.1, hl_p2_omega.2.1, hl_p2_omega.2.2]; norm_num
  have hOB1 : H24K.SAT.OB1 hl_p2_x := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hb3 : 1 < oblX2 hl_p2_x 3 := by rw [hl_p2_obl3.2.1]; norm_num
  have ha2u : ⟪hl_p2_F.N 3, a2u hl_p2_x⟫ ≤ 0 := by
    rw [a2u, hl_p2_omega.1]
    simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc3 : oblX2 (hl_p2_x ∘ Sym.pi24) 3 ≤ 1 := by
    rw [hl_p2_twin_obl3.2.1]; norm_num
  have hl2 : p5L2 hl_p2_x hl_p2_F = 1 / 5 := by
    rw [p5L2_eq_inv_one_add_omega5 hl_p2_F (by rw [hl_p2_omega.2.2]; norm_num), hl_p2_omega.2.2]
    norm_num
  have hn3 : 0 < ⟪hl_p2_F.N 3, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]
    simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hn8 : 0 < ⟪hl_p2_F.N 8, p5W2 hl_p2_x hl_p2_F⟫ := by
    rw [p5W2, hl2]
    simp [hl_p2_F, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hb34 : oblX2 hl_p2_x 3 < oblX2 hl_p2_x 4 := by
    rw [hl_p2_obl3.2.1, hl_p2_obl4.2.1]; norm_num
  exact ⟨hCb, hOB1, hl_p2_a236E, hb3, ha2u, hl_p2_faceV3Crown, hc3, hl_p2_faceE0Crown,
    hl_p2_twin_a236E, p5L2_lt_one hl_p2_F (by rw [hl_p2_omega.2.2]; norm_num), hn3,
    p5W2_neg_N4_pos_of_cbarIn hl_p2_F hCb, p5W2_N6_pos hl_p2_F (by rw [hl_p2_omega.2.2]; norm_num),
    hn8, hl_p2_not_rim hl2, hb34⟩

end Minimality.T24.Cell
