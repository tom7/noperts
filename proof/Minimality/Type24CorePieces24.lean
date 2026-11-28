module

public import Minimality.Type24CorePieces20
public import Minimality.Type24FaceU

/-!
# Type 24 Core Pieces 24 (Task HJ)

Counterexample to `0 < C164K x` on the `0 ≤ ⟪F.N 4, x 3 - x 2⟫` branch of `FaceUCrownE0`:

Under `CbarIn x`, `H24K.SAT.OB1 x`, `A236E x F`, `1 < oblX2 x 3`, `0 < ⟪F.N 3, a2u x⟫`,
`FaceUCrownE0 x F` (`Type24FaceU.lean`), `oblX6 x 3 < oblX6 x 4`, `oblX0 x 3 < oblX0 x 4`,
`(oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)`,
and `0 ≤ ⟪F.N 4, x 3 - x 2⟫` (in fact `0 < ⟪F.N 4, x 3 - x 2⟫`), `0 < C164K x` is **FALSE**:
- `FaceUCrownE0` checks `¬ CpDepthOK(z0, z6, z3, z5)` and
  `¬ (0 < ⟪-F.N 2, E0⟫ ∧ 0 < ⟪F.N 4, E0⟫ ∧ CpDepthOK(z0, z5, z2, z6))` at `E0 = x 3 - x 2`.
- At a tie `⟪x 5, E0⟫ = ⟪x 0, E0⟫` (`z5(E0) = z0(E0)`), **both** `CpDepthOK` predicates fail
  simultaneously, so `FaceUCrownE0` holds even with `0 < ⟪F.N 4, E0⟫` and `0 < ⟪-F.N 2, E0⟫`.
- **`hj_counterexample`:** explicit rational configuration (`ex24_x`, `ex24_F`, with
  `e0 = (6, 0, 0)`, `e2 = (0, 2, 0)`, `e6 = (0, 0, 2)` and integer-normal `S0xFac`)
  satisfying all Task HJ hypotheses jointly with `C164K ex24_x < 0` (`-16389/11648 < 0`?
  proved directly via `C164K ex24_x < 0`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

private noncomputable def ex24_x : Fin 7 → ℝ³ := ![
  !₂[6, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 2, 0],
  !₂[31/10, 27/10, 5/2],
  !₂[25/8, 1/2, 3],
  !₂[24/5, 23/5, 1/5],
  !₂[0, 0, 2]
]

private noncomputable def ex24_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, 0],
  !₂[1, 3, -63],
  !₂[548, 121, 505],
  !₂[4, -49, 12],
  !₂[-1, 0, 0],
  !₂[-318, 569, 235],
  !₂[-32, 31, 31],
  !₂[-196, 123, 551]
]

private noncomputable def ex24_F : S0xFac 9 s0x_S24 ex24_x where
  f t p := ⟪ex24_N t, p⟫ + (![0, 0, -6, -3288, -24, 0, -1138, -62, -1102] : Fin 9 → ℝ) t
  N := ex24_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

private lemma ex24_not_segLet_of_both_le {k : ℕ} (P : Fin k → ℝ³) (i : Fin 4 ⊕ Fin k)
    (h0 : ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 3 - ex24_x 2⟫ ≤ 0)
    (h1 : ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 6 - ex24_x 2⟫ ≤ 0) :
    ¬ A236Piece ex24_F P := by
  intro hseg
  rcases hseg.1 i with h | h <;> linarith

private lemma ex24_not_segLet_of_cross {k : ℕ} (P : Fin k → ℝ³) (i j : Fin 4 ⊕ Fin k)
    (hi0 : ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 3 - ex24_x 2⟫ ≤ 0)
    (hj1 : ⟪Sum.elim (a236Fac ex24_F) P j, ex24_x 6 - ex24_x 2⟫ ≤ 0)
    (hi1 : 0 < ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 6 - ex24_x 2⟫)
    (hj0 : 0 < ⟪Sum.elim (a236Fac ex24_F) P j, ex24_x 3 - ex24_x 2⟫)
    (hcr : 0 ≤ ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 3 - ex24_x 2⟫ *
               ⟪Sum.elim (a236Fac ex24_F) P j, ex24_x 6 - ex24_x 2⟫ -
               ⟪Sum.elim (a236Fac ex24_F) P i, ex24_x 6 - ex24_x 2⟫ *
               ⟪Sum.elim (a236Fac ex24_F) P j, ex24_x 3 - ex24_x 2⟫) :
    ¬ A236Piece ex24_F P := by
  intro hseg
  have := hseg.2 i j hi0 hj1 hi1 hj0
  linarith

/-- **Counterexample to `0 < C164K x` on the `0 ≤ ⟪F.N 4, x 3 - x 2⟫` branch:**
`ex24_x, ex24_F` satisfies `CbarIn`, `OB1`, `A236E`, `1 < b3`, `0 < ⟪F.N 3, a2u x⟫`,
`FaceUCrownE0` (via the tie `z5(E0) = z0(E0)`), `c3 < c4`, `a3 < a4`, `P2b`, and
`0 < ⟪F.N 4, x 3 - x 2⟫`, yet `C164K ex24_x < 0`. -/
theorem hj_counterexample :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ A236E x F ∧
      1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧ FaceUCrownE0 x F ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧
      (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) <
        omega5 x * (oblX6 x 4 - oblX6 x 3) ∧
      0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧ C164K x < 0 := by
  refine ⟨ex24_x, ex24_F, ?_⟩
  have hdet : det24 ex24_x = 24 := by
    simp [det24, vol3, ex24_x]; norm_num
  have ha3 : oblX0 ex24_x 3 = 31/60 := by
    rw [oblX0, vol3, hdet]; simp [ex24_x]; norm_num
  have hb3 : oblX2 ex24_x 3 = 27/20 := by
    rw [oblX2, vol3, hdet]; simp [ex24_x]; norm_num
  have hc3 : oblX6 ex24_x 3 = 5/4 := by
    rw [oblX6, vol3, hdet]; simp [ex24_x]; norm_num
  have ha4 : oblX0 ex24_x 4 = 25/48 := by
    rw [oblX0, vol3, hdet]; simp [ex24_x]; norm_num
  have hb4 : oblX2 ex24_x 4 = 1/4 := by
    rw [oblX2, vol3, hdet]; simp [ex24_x]; norm_num
  have hc4 : oblX6 ex24_x 4 = 3/2 := by
    rw [oblX6, vol3, hdet]; simp [ex24_x]; norm_num
  have ha5 : oblX0 ex24_x 5 = 4/5 := by
    rw [oblX0, vol3, hdet]; simp [ex24_x]; norm_num
  have hb5 : oblX2 ex24_x 5 = 23/10 := by
    rw [oblX2, vol3, hdet]; simp [ex24_x]; norm_num
  have hc5 : oblX6 ex24_x 5 = 1/10 := by
    rw [oblX6, vol3, hdet]; simp [ex24_x]; norm_num
  have hw3 : omega3 ex24_x = 96/31 := by rw [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 ex24_x = 49/12 := by rw [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 ex24_x = 21 := by rw [omega5, ha5, hb5, hc5]; norm_num
  have hD : 0 ≤ Delta24 ex24_x := by rw [Delta24, hw3, hw4, hw5]; norm_num
  have hCbar : CbarIn ex24_x :=
    ⟨by rw [hw3]; norm_num, by rw [hw4]; norm_num, by rw [hw5]; norm_num, hD⟩
  have hOB1 : H24K.SAT.OB1 ex24_x := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha2u : a2u ex24_x = !₂[6, 0, 192/31] := by
    rw [a2u, hw3]
    ext i; fin_cases i <;> simp [ex24_x] <;> norm_num
  have hN3 : 0 < ⟪ex24_F.N 3, a2u ex24_x⟫ := by
    rw [ha2u]
    simp [ex24_F, ex24_N, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hA236E : A236E ex24_x ex24_F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Piece 1: x1 - x0 <= 0 at E0 and E1
      apply ex24_not_segLet_of_both_le ![ex24_x 1 - ex24_x 0] (Sum.inr 0)
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
    · -- Piece 2: x5 - x0 <= 0 at E0 and E1
      apply ex24_not_segLet_of_both_le ![ex24_x 5 - ex24_x 0, ex24_x 6 - ex24_x 0] (Sum.inr 0)
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · -- Piece 3: F.N 1 (rising: <= 0 at E0, > 0 at E1) vs x5 - x0? Wait: x3 - x0 (falling) vs F.N 1 (rising)
      -- Check: F.N 1 at E0 = -7/10 <= 0, at E1 = 2 > 0; F.N 4 at E0 = 27/40? No, x3 - x0 vs F.N 1:
      -- Actually F.N 1 at E0 = -7/10, at E1 = 2; F.N 3 at E0 = 1369/5 > 0, at E1 = 368/5? Let's use F.N 1 vs x5 - x0:
      -- x5 - x0 at E0 = 0, at E1 = -24/5! So x5 - x0 <= 0 at E0 and <= 0 at E1!
      apply ex24_not_segLet_of_both_le ![ex24_x 5 - ex24_x 0, ex24_x 3 - ex24_x 0] (Sum.inr 0)
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · -- Piece 4: x3 - x6 (falling: > 0 at E0, < 0 at E1) vs F.N 1 (rising: < 0 at E0, > 0 at E1)
      --Wait: x3 - x6 at E0 = 31/10*6 + 7/10*2 + 1/2*2? Let's check: E0 = (31/10, 7/10, 5/2), E1 = (0, -2, 2).
      -- x5 - x3 = (17/10, 19/10, -23/10) -> at E0: < 0? Let's check!
      -- E0 = (31/10, 7/10, 5/2), E1 = (0, -2, 2).
      -- F.N 1 = (0, -1, 0): at E0 = -7/10 <= 0, at E1 = 2 > 0.
      -- x5 - x3 at E0 = 31*17/100 + 7*19/100 - 25*23/100 = (527 + 133 - 575)/100 = 85/100 > 0.
      -- x5 - x3 at E1 = -38/10 - 46/10 = -84/10 <= 0.
      -- Cross: (-7/10)*(-84/10) - 2*(85/100) = 588/100 - 170/100 = 418/100 >= 0!
      apply ex24_not_segLet_of_cross ![ex24_x 3 - ex24_x 6, ex24_x 5 - ex24_x 3]
        (Sum.inl 0) (Sum.inr 1)
      · simp [a236Fac, ex24_F, ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [a236Fac, ex24_F, ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      · simp [a236Fac, ex24_F, ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · -- Piece 5: x1 - x6 = (0, 0, -2) -> at E0 = -5 <= 0, at E1 = -4 <= 0!
      apply ex24_not_segLet_of_both_le ![ex24_x 6 - ex24_x 3, ex24_x 1 - ex24_x 6] (Sum.inr 1)
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
      · simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
    · -- Piece 6: a236Q <= 0 at BOTH E0 and E1!
      apply ex24_not_segLet_of_both_le ![a236Q ex24_x, ex24_x 3 - ex24_x 0, ex24_x 6 - ex24_x 0]
        (Sum.inr 0)
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        rw [inner_a236Q, hdet]; simp [Split.det3, ex24_x]; norm_num
      · simp only [Sum.elim_inr, Matrix.cons_val_zero]
        rw [inner_a236Q, hdet]; simp [Split.det3, ex24_x]; norm_num
  have hFaceU : FaceUCrownE0 ex24_x ex24_F := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
    · right; rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · right; left; rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · right; rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · left; rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · intro hcp
      have h05 : ⟪ex24_x 5, a2u ex24_x⟫ < ⟪ex24_x 0, a2u ex24_x⟫ := by
        rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      have h35 : ⟪ex24_x 5, a2u ex24_x⟫ < ⟪ex24_x 3, a2u ex24_x⟫ := by
        rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      have h36 : ⟪ex24_x 6, a2u ex24_x⟫ < ⟪ex24_x 3, a2u ex24_x⟫ := by
        rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      have h06 : ⟪ex24_x 6, a2u ex24_x⟫ < ⟪ex24_x 0, a2u ex24_x⟫ := by
        rw [ha2u]; simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact hcp.2.2.2.2.2 ⟨h06, h36, h35, h05⟩
    · intro ⟨_, hcp⟩
      -- Tie z5(E0) = z0(E0)!
      have htie : ⟪ex24_x 5, ex24_x 3 - ex24_x 2⟫ = ⟪ex24_x 0, ex24_x 3 - ex24_x 2⟫ := by
        simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact hcp.2.2.2.1 htie.symm
    · intro ⟨_, _, hcp⟩
      have htie : ⟪ex24_x 5, ex24_x 3 - ex24_x 2⟫ = ⟪ex24_x 0, ex24_x 3 - ex24_x 2⟫ := by
        simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      exact hcp.1 htie
  have hK : C164K ex24_x < 0 := by
    have hh0 : h236 ex24_x 0 = 127/31 := by
      rw [(h236_vals (M4.type24OfFac ex24_F)).2.1, hw3]; norm_num
    have hh4 : h236 ex24_x 4 = 1 + (96/31) * (25/48) - 1/4 - 3/2 := by
      rw [h236, hw3, ha4, hb4, hc4]
    rw [C164K, hh0, hh4]
    simp [ex24_x, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨hCbar, hOB1, hA236E, by rw [hb3]; norm_num, hN3, hFaceU,
    by rw [hc3, hc4]; norm_num, by rw [ha3, ha4]; norm_num,
    by rw [ha3, ha4, hb3, hb4, hc3, hc4, hw5]; norm_num, ?_, hK⟩
  simp [ex24_F, ex24_N, ex24_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Minimality.T24.Cell
