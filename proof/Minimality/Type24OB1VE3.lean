module

public import Minimality.Type24OB1Frontier

/-!
# Type 24 on `OB1`: the `0536.t4_40_46` closer of V/E pairs at `T = x₄ - x₀` (nopert229 notes/OB1-ASSEMBLY.md, OB1VE3)

`ve2_not_wallE_0536t4_of_E0` (Type24OB1VE2) asks for `z₅ < z₃ < z₆` at `T = x₄ - x₀`.  That order is FALSE on exact V/E
residue pairs (fixed-shape LP witnesses, notes OB1VE3: `z₃ < z₅` there); what the germ needs is only that the 4-rim
`(z₀, z₆, z₃, z₅)` is crown-free at `T`.  Here:

- the five wall forms at `T` in oblique / height letters: `-N₀`, `-N₂` automatic, `-N₅ ⇔ a₄ > 1`
  (`ve3_N5_T`), `-N₇ ⇔ h₄ > h₀` (`ve3_N7_T`), and `h₄ > h₀ ⇒ a₄ > 1` (`ve3_a4_of_h`); `ve3_fac_T`;
- `ve3_not_wallE_0536t4_of_T`: facet letters, `z₃ < z₆`, the second crown `max(z₀, z₃) ≤ min(z₆, z₅)` false, and no
  tie `z₀ = z₆`, `z₃ = z₅`, `z₅ = z₀` give `¬ WallE_cell0536_t4_40_46` (the first crown dies by `z₃ < z₆`);
- the twin identity `ve3_T36_twin`: `⟪x₆ - x₃, T⟫ = -⟪x'₅ - x'₀, E₀'⟫` (`x' = x ∘ π₂₄`, `E₀' = x'₃ - x'₂`), so the
  twin's FaceE0High letter `z'₅ ≤ z'₀` at `E₀'` is `z₃ ≤ z₆` at `T` (`ve3_z36_of_twin`);
- the open Props `OB1VE3Fac` (`h₀ < h₄`, `f₆(x₄) < f₆(x₀)` on the V side) and `OB1VE3Rim` (the rim letters at `T`),
  `ve3_0536_of_parts : OB1VE3Fac → OB1VE3Rim → OB1VE0536`, and the frontier with these two in place of `OB1VE0536`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## Facet letters at `T = x₄ - x₀` -/

/-- Facet `5` (`126`, `a = 0`): `⟪N₅, x₄ - x₀⟫ = (a₄ - 1) f₅(x₀)`. -/
theorem ve3_N5_T (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
  rw [← F.hN 5 (x 4) (x 0)]
  have e := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  linear_combination e

/-- Facet `7` (`236`): `⟪N₇, x₄ - x₀⟫ = (h₄ - h₀) f₇(x₁)`. -/
theorem ve3_N7_T (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, x 4 - x 0⟫ = (h236 x 4 - h236 x 0) * F.f 7 (x 1) := by
  rw [← F.hN 7 (x 4) (x 0), fac7_eq_h236 F 4, fac7_eq_h236 F 0]
  ring

/-- `h₄ > h₀` forces `a₄ > 1` (`h₄ - h₀ = ω₃ (a₄ - 1) - b₄ - c₄`, `b₄, c₄ > 0`). -/
theorem ve3_a4_of_h (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hh : h236 x 0 < h236 x 4) :
    1 < oblX0 x 4 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have e0 : oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0 := ⟨T.oblX0_zero', Type24.oblX2_zero, Type24.oblX6_zero⟩
  unfold h236 at hh
  rw [e0.1, e0.2.1, e0.2.2] at hh
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg h3.le (sub_nonneg.mpr hc)]

/-- **The five wall forms of `0536.t4_40_46` at `T`** from `h₀ < h₄` and `f₆(x₄) < f₆(x₀)` (`ω₃ > 0`). -/
theorem ve3_fac_T (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hh : h236 x 0 < h236 x 4)
    (h6 : F.f 6 (x 4) < F.f 6 (x 0)) : ∀ i, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, x 4 - x 0⟫ := by
  have ha4 := ve3_a4_of_h F h3 hh
  have hf : ∀ i, (wall_cell0536_t4_40_46 F).fac i = -F.N (![0, 2, 5, 6, 7] i) := by
    intro i; fin_cases i <;> rfl
  intro i; rw [hf i, inner_neg_left, neg_pos]; fin_cases i
  · show ⟪F.N 0, x 4 - x 0⟫ < 0
    rw [← F.hN 0 (x 4) (x 0), F.zero 0 0 (by decide)]
    linarith [F.neg 0 4 (by decide)]
  · show ⟪F.N 2, x 4 - x 0⟫ < 0
    rw [← F.hN 2 (x 4) (x 0), F.zero 2 0 (by decide)]
    linarith [F.neg 2 4 (by decide)]
  · show ⟪F.N 5, x 4 - x 0⟫ < 0
    rw [ve3_N5_T F]
    nlinarith [F.neg 5 0 (by decide)]
  · show ⟪F.N 6, x 4 - x 0⟫ < 0
    rw [← F.hN 6 (x 4) (x 0)]
    linarith
  · show ⟪F.N 7, x 4 - x 0⟫ < 0
    rw [ve3_N7_T F]
    nlinarith [F.neg 7 1 (by decide)]

/-! ## The rim at `T` -/

/-- **The `0536.t4_40_46` closer at `T`:** the five wall forms positive at `T = x₄ - x₀`, `z₃ < z₆`, the second
crown `max(z₀, z₃) ≤ min(z₆, z₅)` false, and no tie `z₀ = z₆`, `z₃ = z₅`, `z₅ = z₀` (all depths at `T`). -/
theorem ve3_not_wallE_0536t4_of_T (F : S0xFac 9 s0x_S24 x)
    (hfac : ∀ i, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, x 4 - x 0⟫)
    (h36 : ⟪x 3, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫)
    (hc2 : ¬ (max ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫ ≤ min ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫))
    (h06 : ⟪x 0, x 4 - x 0⟫ ≠ ⟪x 6, x 4 - x 0⟫) (h35 : ⟪x 3, x 4 - x 0⟫ ≠ ⟪x 5, x 4 - x 0⟫)
    (h50 : ⟪x 5, x 4 - x 0⟫ ≠ ⟪x 0, x 4 - x 0⟫) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  have nc1 : ¬ (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ min ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫) := by
    intro h; linarith [le_max_left ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫, min_le_right ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫]
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0536.r i)) (x 4 - x 0)
    h06 h36.ne' h35 h50 nc1 hc2
  exact not_wallE_of_germ_E0 F cell0536 (wall_cell0536_t4_40_46 F) _ (fun i => Or.inl (hfac i))
    (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

/-- **Twin identity:** `⟪x₆ - x₃, x₄ - x₀⟫ = -⟪x'₅ - x'₀, x'₃ - x'₂⟫` for `x' = x ∘ π₂₄` (`π₂₄` swaps `2 ↔ 6`,
`4 ↔ 5`): the twin's `E₀'`-letter `z'₅ ≤ z'₀` is `z₃ ≤ z₆` at `T`. -/
theorem ve3_T36_twin :
    ⟪x 6 - x 3, x 4 - x 0⟫ =
      -⟪(x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ := by
  have h5 : (x ∘ Sym.pi24) 5 = x 4 := rfl
  have h0 : (x ∘ Sym.pi24) 0 = x 0 := rfl
  have h3 : (x ∘ Sym.pi24) 3 = x 3 := rfl
  have h2 : (x ∘ Sym.pi24) 2 = x 6 := rfl
  rw [h5, h0, h3, h2, real_inner_comm (x 3 - x 6) (x 4 - x 0), ← inner_neg_left, neg_sub]

/-- The twin's FaceE0High letter `z'₅ ≤ z'₀` at `E₀'` gives `z₃ ≤ z₆` at `T`. -/
theorem ve3_z36_of_twin
    (h : ⟪(x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ ≤ 0) :
    ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫ := by
  have e := ve3_T36_twin (x := x)
  rw [inner_sub_left] at e
  linarith

/-! ## The open Props and the frontier -/

/-- The V-side facet letters: `h₀ < h₄` and `f₆(x₄) < f₆(x₀)`. -/
def VE3FacLet (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  h236 x 0 < h236 x 4 ∧ F.f 6 (x 4) < F.f 6 (x 0)

/-- The V-side rim letters at `T = x₄ - x₀`: `z₃ < z₆`, the second crown false, no tie `z₀ = z₆`, `z₃ = z₅`,
`z₅ = z₀`. -/
def VE3RimLet (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 3, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ ∧
    ¬ (max ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫ ≤ min ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫) ∧
    ⟪x 0, x 4 - x 0⟫ ≠ ⟪x 6, x 4 - x 0⟫ ∧ ⟪x 3, x 4 - x 0⟫ ≠ ⟪x 5, x 4 - x 0⟫ ∧
    ⟪x 5, x 4 - x 0⟫ ≠ ⟪x 0, x 4 - x 0⟫

theorem ve3_not_wallE_of_let (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hF : VE3FacLet x F)
    (hR : VE3RimLet x) : ¬ WallE_cell0536_t4_40_46 x F :=
  ve3_not_wallE_0536t4_of_T F (ve3_fac_T F hC.1 hF.1 hF.2) hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2

/-- **[OPEN] `OB1VE3Fac`:** on a V/E pair the V side has `h₀ < h₄` and `f₆(x₄) < f₆(x₀)` (Gram-free letters).
[SAMPLED, notes OB1VE3.]  FALSE as stated (Carbon A107, `q107_ve_h0_eq_h4`: `h₀ = h₄ = 117/56` on a V/E pair; EXACT
except the `CWinHyp` / `PWinHyp` conjuncts of the twin's E residue, notes OB1VE4).  Tie-tolerant replacement:
`OB1VE4Fac` (`h₀ ≤ h₄`, Type24OB1VE4). -/
def OB1VE3Fac : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → VE3FacLet x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → VE3FacLet (x ∘ Sym.pi24) (Sym.sym24 F))

/-- **[OPEN] `OB1VE3Rim`:** on a V/E pair the V side has the rim letters at `T`.  [SAMPLED, notes OB1VE3.]  FALSE as
stated (Carbon A107, `q107_ve_z3_eq_z6`: `z₃(T) = z₆(T) = 16/5` on a V/E pair; EXACT except the `CWinHyp` / `PWinHyp`
conjuncts of the twin's E residue, notes OB1VE4).  Tie-tolerant replacement: `OB1VE4Rim` + `OB1VE4Tie`
(Type24OB1VE4). -/
def OB1VE3Rim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → VE3RimLet x) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → VE3RimLet (x ∘ Sym.pi24))

theorem ve3_0536_of_parts (hF : OB1VE3Fac) (hR : OB1VE3Rim) : OB1VE0536 := by
  intro x F hC hO hA hA'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  obtain ⟨f1, f2⟩ := hF x F hC hO hA hA'
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  exact ⟨fun h => ve3_not_wallE_of_let F hC (f1 h) (r1 h),
    fun h => ve3_not_wallE_of_let (Sym.sym24 F) hC' (f2 h) (r2 h)⟩

/-- **The OB1 frontier with the V/E Prop split:** `frontier_openOB1` with `OB1VE3Fac` and `OB1VE3Rim` in place of
`OB1VE0536`. -/
theorem ve3_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UMLo) (hH : OB1UMHi)
    (hE : OB1EE3Rest) (hS : OB1EE4PShapePair) (hR : OB1EE3PMRim) (hVF : OB1VE3Fac) (hVR : OB1VE3Rim) :
    OpenOB1 :=
  frontier_openOB1 hT hW hL hH hE hS hR (ve3_0536_of_parts hVF hVR)

end Minimality.T24.Cell
