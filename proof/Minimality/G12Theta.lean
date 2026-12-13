module

public import Minimality.FootView016b
public import Minimality.FrameMotionRows
public import Minimality.Type24CoverOB1

/-!
# G12Theta — `theta(1/2)` Uniform `G12` Closer (`HT247`)

1. `thetaHalfView x`: `u = (Matrix.of (frameGram x 1 0 2 6))⁻¹ *ᵥ ![0, 1, 1 / 2]`
   (the `theta(1/2)` view in the `x 1` frame `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`).
2. `thetaHalfFacings x F`: the exact 9-facet sign vector `[-1, -1, -1, 1, -1, -1, 1, 1, 1]`
   observed at all `G12` `(-not_FreeAny_bank)` witnesses (`U = {3, 6, 7, 8}`, `Dn = {0, 1, 2, 4, 5}`).
3. `cyc_r04625`: `S0xCycUD s0x_S24 ![0, 4, 6, 2, 5] {3, 6, 7, 8} {0, 1, 2, 4, 5}` (`by decide`).
4. `thetaHalfHeights x` and `thetaHalf_heights_unimodal`: cyclic unimodality of `y₂ + (1/2) y₆`
   on rim `0-4-6-2-5`.
5. `isRupert_of_thetaHalf`: `IsRupert (univ.image x)` via `FrameMotionRows.isRupert_of_frameLexTilt_fac24`.
-/

@[expose] public section

namespace Minimality.G12Theta

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.Frame Minimality.FrameMotionRows Minimality.RimCell Minimality.CoverOB1

/-- `theta(1/2)` frame-coordinate view `G⁻¹ *ᵥ ![0, 1, 1 / 2]` in the `x 1` frame `(1, 0, 2, 6)`. -/
noncomputable def thetaHalfView (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  (Matrix.of (frameGram x 1 0 2 6))⁻¹ *ᵥ ![0, 1, 1 / 2]

/-- Exact 9-facet sign pattern `[-1, -1, -1, 1, -1, -1, 1, 1, 1]` for `theta(1/2)` on `G12`:
`U = {3, 6, 7, 8}` (`0345, 235, 236, 346`), `Dn = {0, 1, 2, 4, 5}` (`012, 016, 025, 046, 126`). -/
def thetaHalfFacings (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let u := emb (frameE x 1 0 2 6) (thetaHalfView x)
  ⟪F.N 0, u⟫ < 0 ∧ ⟪F.N 1, u⟫ < 0 ∧ ⟪F.N 2, u⟫ < 0 ∧
  0 < ⟪F.N 3, u⟫ ∧ ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 5, u⟫ < 0 ∧
  0 < ⟪F.N 6, u⟫ ∧ 0 < ⟪F.N 7, u⟫ ∧ 0 < ⟪F.N 8, u⟫

def r04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem inj_r04625 : Function.Injective r04625 := by decide

theorem cyc_r04625 : S0xCycUD s0x_S24 r04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide

/-- Height `y₂ + (1/2) y₆` in the `x 1` frame `(1, 0, 2, 6)`. -/
noncomputable def thetaHalfH (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  frameY x 1 0 2 6 i 1 + (1 / 2) * frameY x 1 0 2 6 i 2

/-- Strict unimodal height order on `0-4-6-2-5`: `0 < h 4 < h 6 < h 5 < h 2 = 1` (or `h 0 = 0 < h 4 < 1/2 < h 5 < 1`). -/
def thetaHalfHeights (x : Fin 7 → ℝ³) : Prop :=
  thetaHalfH x 0 < thetaHalfH x 4 ∧
  thetaHalfH x 4 < thetaHalfH x 6 ∧
  thetaHalfH x 6 < thetaHalfH x 2 ∧
  thetaHalfH x 5 < thetaHalfH x 2 ∧
  thetaHalfH x 0 < thetaHalfH x 5 ∧
  thetaHalfH x 4 ≠ thetaHalfH x 5 ∧
  thetaHalfH x 6 ≠ thetaHalfH x 5

theorem thetaHalf_heights_unimodal {x : Fin 7 → ℝ³} (hh : thetaHalfHeights x) :
    IsCyclicUnimodal (fun i : ZMod 5 => thetaHalfH x (r04625 i)) := by
  rcases hh with ⟨h04, h46, h62, h52, h05, h45, h65⟩
  have h06 : thetaHalfH x 0 < thetaHalfH x 6 := lt_trans h04 h46
  have h02 : thetaHalfH x 0 < thetaHalfH x 2 := lt_trans h06 h62
  have h42 : thetaHalfH x 4 < thetaHalfH x 2 := lt_trans h46 h62
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [r04625] at hij
    all_goals first
      | rfl
      | exact absurd hij h04.ne | exact absurd hij.symm h04.ne
      | exact absurd hij h06.ne | exact absurd hij.symm h06.ne
      | exact absurd hij h02.ne | exact absurd hij.symm h02.ne
      | exact absurd hij h05.ne | exact absurd hij.symm h05.ne
      | exact absurd hij h46.ne | exact absurd hij.symm h46.ne
      | exact absurd hij h42.ne | exact absurd hij.symm h42.ne
      | exact absurd hij h45 | exact absurd hij.symm h45
      | exact absurd hij h62.ne | exact absurd hij.symm h62.ne
      | exact absurd hij h65 | exact absurd hij.symm h65
      | exact absurd hij h52.ne | exact absurd hij.symm h52.ne
  · refine Finset.card_eq_one.mpr ⟨3, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj => ?_⟩⟩
    · have hz : (3 : ZMod 5) - 1 = 2 ∧ (3 : ZMod 5) + 1 = 4 := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz.1, hz.2]
      exact ⟨h62, h52⟩
    · rw [Finset.mem_filter] at hj
      rcases hj with ⟨_, hj1, hj2⟩
      have hz : (0 : ZMod 5) - 1 = 4 ∧ (0 : ZMod 5) + 1 = 1 ∧
                (1 : ZMod 5) - 1 = 0 ∧ (1 : ZMod 5) + 1 = 2 ∧
                (2 : ZMod 5) - 1 = 1 ∧ (2 : ZMod 5) + 1 = 3 ∧
                (4 : ZMod 5) - 1 = 3 ∧ (4 : ZMod 5) + 1 = 0 := by decide
      have hj0 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hev : r04625 0 = 0 ∧ r04625 1 = 4 ∧ r04625 2 = 6 ∧ r04625 3 = 2 ∧ r04625 4 = 5 := by decide
      rcases hj0 with rfl | rfl | rfl | rfl | rfl
      · rw [hz.1] at hj1; rw [hz.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.2.2.2.2, hev.1] at hj1; rw [hev.2.1, hev.1] at hj2; linarith
      · rw [hz.2.2.1] at hj1; rw [hz.2.2.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.1, hev.2.1] at hj1; rw [hev.2.2.1, hev.2.1] at hj2; linarith
      · rw [hz.2.2.2.2.1] at hj1; rw [hz.2.2.2.2.2.1] at hj2; dsimp only at hj1 hj2; rw [hev.2.1, hev.2.2.1] at hj1; rw [hev.2.2.2.1, hev.2.2.1] at hj2; linarith
      · rfl
      · rw [hz.2.2.2.2.2.2.1] at hj1; rw [hz.2.2.2.2.2.2.2] at hj2; dsimp only at hj1 hj2; rw [hev.2.2.2.1, hev.2.2.2.2] at hj1; rw [hev.1, hev.2.2.2.2] at hj2; linarith

/-- **`theta(1/2)` `IsRupert` bridge via `FrameMotionRows.isRupert_of_frameLexTilt_fac24`:**
if every vertex `i : Fin 7` satisfies `FrameLexTiltCert` for `u = thetaHalfView x` and
`(v₁, v₂, σ, τ)` in the `x 1` frame, then `IsRupert (univ.image x)`. -/
theorem isRupert_of_thetaHalf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (v₁ v₂ σ τ : Fin 3 → ℝ)
    (h : ∀ i : Fin 7, FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6)
      (thetaHalfView x) v₁ v₂ σ τ (frameY x 1 0 2 6 i)) :
    IsRupert (univ.image x) :=
  isRupert_of_frameLexTilt_fac24 F (thetaHalfView x) v₁ v₂ σ τ h

end Minimality.G12Theta
