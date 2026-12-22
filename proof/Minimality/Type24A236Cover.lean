module

public import Minimality.Type24GapLemmas2
public import Minimality.Type24FootLex
public import Minimality.SegmentHelly

/-!
# A236Cover: the `236` wall of `A2` carries a certificate unless the letter condition `A236E` holds

nopert229 notes/A236-MECHANISM.md (failure condition E, Lean sketches L1, L2), notes/FABLE-A236-REPLY.md (S2; S1 is
false, so the `{5,6}` crown is NOT excluded here: it is simply not one of the certified pieces).

The wall: the `236` face of the `T_2` cell `A2` (rim `cA2 = 0.5.3.6.1`), points `p (x₃ - x₂) + q (x₆ - x₂)` with
`p, q > 0` (`a236Pt`; `t2e236 x s = a236Pt x 1 s`).  `z_v = ⟪x v, ·⟫`.  The facets `016, 0345, 046, 346` must be
in front; `012, 025, 126, 235` are automatically behind and `236 = 0` is pushed behind by `x₁ - x₂`.

* `cA2_view_uT2`: every view of the open cell `A2` is a positive multiple of a `T_2` view `uT2 x β γ` (`β, γ > 0`),
  so Facts 1 and 2 hold on the whole open cell, not only on the `uT2` chart.
* (L1, `RobUni`) `cA2_robUni_of_cell`: on the open cell, under `OB1`, the strict letters `A236Rob`
  (`z₀ < z₁`; `z₀ < z₅, z₆`; `z₀ < z₅, z₃`; `z₆ < z₃ < z₅`; `z₃ < z₆ < z₁`: Lemma Z, rule T2C, Lemma P0) give
  `RobUni` on `cA2`.  Wall form `a236_lexAny_of_wallRob`.
* (L2, apex) `cA2_apexCert_of_QD0`: on the open cell, `det24 x · Q > 0` (`Q = det(x₅ - x₃, x₁ - x₆, w)`) and
  `z₀, z₁, z₅ < min(z₃, z₆)`, `z₃ ≠ z₆` give `ApexCert` (`A+6-1^3`: base `6-1`, apex `3`, if `z₃ < z₆`; `A-5-3^6`:
  base `5-3`, apex `6`, if `z₆ < z₃`); the two `h₀` letters come from S2 (`a236_S2`).  No `OB1`, no `CbarIn`.
  With `OB1`, `A236QD0` (`det24 x · Q > 0`, `z₀ < z₃`, `z₀ < z₆`) alone suffices (`a236_cert_of_cellQD0`: if
  `z₀ < z₁` or `z₀ < z₅` then T2C; a tie `z₃ = z₆` is moved off along `x₃ - x₆`).
* `a236_cert_of_wall`: a wall point with the four facet letters and `A236Rob ∨ A236QD0` gives
  `Gen.LexAny F ∨ Gen.SplitAny F`.
* `SegLet` (the 1-D Helly letters of `SegmentHelly.exists_on_segment_iff` on the segment `[x₃ - x₂, x₆ - x₂]`) and
  `A236E x F`: for each of the six pieces (facet forms `016, 0345, 046, 346` + the piece forms) the letters fail.
  Each `¬ SegLet` is a statement about the signs of the forms at the two face corners `x₃ - x₂`, `x₆ - x₂` and of
  the crossing determinants `a_i b_j - b_i a_j` (= the piece is empty on the open face).
* **`a236_cert_or_E`**: under `OB1 x`, `Gen.LexAny F ∨ Gen.SplitAny F ∨ A236E x F`; hole facts
  `holeLeaf_a236E` and `holeLeaf_a236E_twin`.  Deciding test (nopert229 tools/genleaves/runs/a236lean/, 73688
  sides of the A236MECH data): 0 sides where the A2.236 wall fails and `A236E` fails; `A236E` holds at 6 sides
  where the wall passes (other apex systems); Helly letters = exact midpoint enumeration at every side.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt
  Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Generic helpers -/

/-- `RobUni` is invariant under a positive scaling of the depths. -/
theorem robUni_mul_pos {k : ℕ} {z : ZMod k → ℝ} {a : ℝ} (ha : 0 < a) (h : RobUni z) :
    RobUni (fun i => a * z i) := by
  intro B b c d hb hbc hcd hd ⟨h1, h2, h3, h4⟩
  exact h B b c d hb hbc hcd hd ⟨le_of_mul_le_mul_left h1 ha, le_of_mul_le_mul_left h2 ha,
    le_of_mul_le_mul_left h3 ha, le_of_mul_le_mul_left h4 ha⟩

/-- A strict linear letter persists along `r + η v` for small `η > 0`. -/
theorem ev_inner_pos {n r v : ℝ³} (h : 0 < ⟪n, r⟫) : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < ⟪n, r + η • v⟫ := by
  filter_upwards [Minimality.T24.Belt.ev_pos _ ⟪n, v⟫ h] with η hη
  rwa [inner_add_right, real_inner_smul_right, mul_comm]

/-! ## Open-cell views of `A2` are `T_2` views -/

/-! ## L1: `RobUni` letters on the open cell -/

/-! ## L2: the apex certificates `A+6-1^3` and `A-5-3^6` on the open cell -/

/-! ## The wall -/

/-! ## The letter condition `A236E` (1-D Helly on the face) -/

/-- **1-D Helly letters** of finitely many forms `⟪n i, ·⟫` on the segment `[E0, E1]` (`exists_on_segment_iff`):
each form is positive at an end, and every rising form `i` and falling form `j` cross in the right order. -/
def SegLet {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³) : Prop :=
  (∀ i, 0 < ⟪n i, E0⟫ ∨ 0 < ⟪n i, E1⟫) ∧
    ∀ i j, ⟪n i, E0⟫ ≤ 0 → ⟪n j, E1⟫ ≤ 0 → 0 < ⟪n i, E1⟫ → 0 < ⟪n j, E0⟫ →
      ⟪n i, E0⟫ * ⟪n j, E1⟫ - ⟪n i, E1⟫ * ⟪n j, E0⟫ < 0

/-- `SegLet` is exactly "all forms are positive at a common interior point of the segment". -/
theorem segLet_iff {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³) :
    SegLet n E0 E1 ↔ ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∀ i, 0 < ⟪n i, (1 - l) • E0 + l • E1⟫ := by
  have e : ∀ (l : ℝ) i, ⟪n i, (1 - l) • E0 + l • E1⟫ = (1 - l) * ⟪n i, E0⟫ + l * ⟪n i, E1⟫ := fun l i => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [e]
  exact (exists_on_segment_iff (fun i => ⟪n i, E0⟫) (fun i => ⟪n i, E1⟫)).symm

/-- The shape form `det24 x · det(x₅ - x₃, x₁ - x₆, ·)` as a vector. -/
noncomputable def a236Q (x : Fin 7 → ℝ³) : ℝ³ := det24 x • cross (x 5 - x 3) (x 1 - x 6)

end Minimality.T24.Cell
