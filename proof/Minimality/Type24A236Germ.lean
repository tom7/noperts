module

public import Minimality.Type24A236Cover
public import Minimality.SegmentGerm

/-!
# Type24A236Germ: germs at an interior point of a wall (A2T7MECH)

The pieces of `A236E` (`Type24A236Cover`) are 1-D Helly conditions `SegLet` on the wall `[x₃ - x₂, x₆ - x₂]` of `A2`
(facet `236` edge-on).  On the in-region census (A2T7MECH) almost every certificate of `A2.t7_32_62` outside
`P1-Z` is a *germ at an explicit point* `p` of the wall: the face start where facet `016` crosses
(`p ∝ x₀ + ω₃ x₆` when `b₃ > 1`), the face end where facet `0345` crosses, or the point `w_Q` where
`Q = det(x₅ - x₃, x₁ - x₆, ·)` vanishes.  This file gives the generic germ lemmas:

* `segLet_of_germ_rise`: at `p = (1 - l₁) E₀ + l₁ E₁` (`0 ≤ l₁ < 1`) every form is `> 0`, or `= 0` and `> 0` at `E₁`.
* `segLet_of_germ_fall`: at `p` (`0 < l₁ ≤ 1`) every form is `> 0`, or `= 0` and `> 0` at `E₀`.
* `a236Piece_of_germ_rise` / `a236Piece_of_germ_fall`: the same for an `A236Piece`, and
  `not_a236E_of_QD0_germ_rise` / `_fall`, `not_a236E_of_T53_germ_rise` / `_fall`, `not_a236E_of_Z_germ_rise` /
  `_fall` for the three pieces that carry the census.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

private theorem seg_point_eq (E0 E1 : ℝ³) (l1 t : ℝ) :
    (1 - (l1 + t * (1 - l1))) • E0 + (l1 + t * (1 - l1)) • E1 = (1 - t) • ((1 - l1) • E0 + l1 • E1) + t • E1 := by
  simp only [smul_add, smul_smul]
  module

private theorem seg_point_eq' (E0 E1 : ℝ³) (l1 t : ℝ) :
    (1 - t * l1) • E0 + (t * l1) • E1 = (1 - t) • E0 + t • ((1 - l1) • E0 + l1 • E1) := by
  simp only [smul_add, smul_smul]
  module

/-- **Germ at an interior point, towards `E1`:** if at `p = (1 - l₁) E₀ + l₁ E₁` with `0 ≤ l₁ < 1` every form is
positive, or vanishes at `p` and is positive at `E₁`, then the Helly letters `SegLet` hold on `[E₀, E₁]`. -/
theorem segLet_of_germ_rise {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³) {l1 : ℝ} (h0 : 0 ≤ l1)
    (h1 : l1 < 1)
    (h : ∀ i, 0 < ⟪n i, (1 - l1) • E0 + l1 • E1⟫ ∨ (⟪n i, (1 - l1) • E0 + l1 • E1⟫ = 0 ∧ 0 < ⟪n i, E1⟫)) :
    SegLet n E0 E1 := by
  obtain ⟨t, ht0, ht1, ht⟩ := Minimality.exists_on_segment_of_germ_left
    (fun i => ⟪n i, (1 - l1) • E0 + l1 • E1⟫) (fun i => ⟪n i, E1⟫) h
  rw [segLet_iff]
  refine ⟨l1 + t * (1 - l1), by nlinarith, by nlinarith, fun i => ?_⟩
  rw [seg_point_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact ht i

/-- **Germ at an interior point, towards `E0`:** if at `p = (1 - l₁) E₀ + l₁ E₁` with `0 < l₁ ≤ 1` every form is
positive, or vanishes at `p` and is positive at `E₀`, then the Helly letters `SegLet` hold on `[E₀, E₁]`. -/
theorem segLet_of_germ_fall {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³) {l1 : ℝ} (h0 : 0 < l1)
    (h1 : l1 ≤ 1)
    (h : ∀ i, 0 < ⟪n i, (1 - l1) • E0 + l1 • E1⟫ ∨ (⟪n i, (1 - l1) • E0 + l1 • E1⟫ = 0 ∧ 0 < ⟪n i, E0⟫)) :
    SegLet n E0 E1 := by
  obtain ⟨t, ht0, ht1, ht⟩ := Minimality.exists_on_segment_of_germ_right
    (fun i => ⟪n i, E0⟫) (fun i => ⟪n i, (1 - l1) • E0 + l1 • E1⟫) h
  rw [segLet_iff]
  refine ⟨t * l1, by positivity, by nlinarith, fun i => ?_⟩
  rw [seg_point_eq', inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact ht i

/-- An `A236Piece` from a germ towards `E₁ = x₆ - x₂` at a point of the `236` wall. -/
theorem a236Piece_of_germ_rise (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) {l1 : ℝ} (h0 : 0 ≤ l1)
    (h1 : l1 < 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) P i, x 6 - x 2⟫)) :
    A236Piece F P :=
  segLet_of_germ_rise _ _ _ h0 h1 h

/-- An `A236Piece` from a germ towards `E₀ = x₃ - x₂` at a point of the `236` wall. -/
theorem a236Piece_of_germ_fall (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) {l1 : ℝ} (h0 : 0 < l1)
    (h1 : l1 ≤ 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) P i, x 3 - x 2⟫)) :
    A236Piece F P :=
  segLet_of_germ_fall _ _ _ h0 h1 h

/-- **`QD0` germ towards `E₁`** (A2T7MECH statements A, `p` = the `016` corner, and D, `p = w_Q` with `Q` rising):
`¬ A236E x F`. -/
theorem not_a236E_of_QD0_germ_rise (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 ≤ l1) (h1 : l1 < 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i,
        (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, x 6 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.2.2.2.2.2 (a236Piece_of_germ_rise F _ h0 h1 h)

/-- **`QD0` germ towards `E₀`** (`p` = the `0345` corner, or `p = w_Q` with `Q` falling): `¬ A236E x F`. -/
theorem not_a236E_of_QD0_germ_fall (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 < l1) (h1 : l1 ≤ 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i,
        (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, x 3 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.2.2.2.2.2 (a236Piece_of_germ_fall F _ h0 h1 h)

/-- **`T2C` (`z₀ < z₅, z₃`) germ towards `E₁`** (A2T7MECH statement B): `¬ A236E x F`. -/
theorem not_a236E_of_T53_germ_rise (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 ≤ l1) (h1 : l1 < 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, x 6 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.2.2.1 (a236Piece_of_germ_rise F _ h0 h1 h)

/-- **`T2C` (`z₀ < z₅, z₃`) germ towards `E₀`:** `¬ A236E x F`. -/
theorem not_a236E_of_T53_germ_fall (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 < l1) (h1 : l1 ≤ 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![x 5 - x 0, x 3 - x 0] i, x 3 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.2.2.1 (a236Piece_of_germ_fall F _ h0 h1 h)

/-- **`Z` (`z₀ < z₁`) germ towards `E₁`:** `¬ A236E x F`. -/
theorem not_a236E_of_Z_germ_rise (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 ≤ l1) (h1 : l1 < 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, x 6 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.1 (a236Piece_of_germ_rise F _ h0 h1 h)

/-- **`Z` (`z₀ < z₁`) germ towards `E₀`** (A2T7MECH statement C, `p` = the `0345` corner): `¬ A236E x F`. -/
theorem not_a236E_of_Z_germ_fall (F : S0xFac 9 s0x_S24 x) {l1 : ℝ} (h0 : 0 < l1) (h1 : l1 ≤ 1)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ ∨
      (⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ = 0 ∧
        0 < ⟪Sum.elim (a236Fac F) ![x 1 - x 0] i, x 3 - x 2⟫)) :
    ¬ A236E x F :=
  fun hE => hE.1 (a236Piece_of_germ_fall F _ h0 h1 h)

end Minimality.T24.Cell
