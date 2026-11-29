module

public import Minimality.Type24OB1EE7

/-!
# Type 24 on `OB1`: E/E pairs outside the P / M class, widened and split by class (nopert229 OB1-ASSEMBLY.md, OB1EE8)

`OB1EE3Rest` (Type24OB1EE3) asks, on an E/E pair with neither side in `a₅ < 1 < a₄`, for `OB1EE2Side` on some side.
Here:
- `OB1EE8Rest`: the same pairs, conclusion widened by the wall `A0.t2_20_50` on either side (`ee8_Side`, the side
  disjunct of `OB1EE5Close`); `ee8_rest_of_ee3 : OB1EE3Rest → OB1EE8Rest`, and `ob1ee5Close_of_ee8` /
  `ee8_frontier_openOB1` = `ob1ee5Close_of_ee7` / `ee7_frontier_openOB1` with `OB1EE8Rest` in place of `OB1EE3Rest`.
  (On the 754 sampled non-P/M pairs the `A0` wall never certifies: the widening is free but unused.)
- The class split `ee8_rest_of_classes : OB1EE8O → OB1EE8MM → OB1EE8Edge → OB1EE8Rest` into SHARP class Props whose
  conclusion uses only the two `B0.t2_20_50` closers (`ee8_B0Close`: end germ or `B0At46`, on some side).
- `ee8_GermLet` (rim letters + key at `t2W x l*`) and `ee8_endGerm_of_let`: the end germ from explicit letters at one
  view (sampled: every end-germ side with an `rForm` order of type `(0, 1)`, `(0, 2)`, `(5, 2)` has them).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The widened rest Prop and the rewired chain -/

/-- A side closer of the widened E/E statement `OB1EE5Close`: `OB1EE2Side` or the wall `A0.t2_20_50`. -/
def ee8_Side (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  OB1EE2Side x F ∨ ¬ WallE_cellA0_t2_20_50 x F

/-- **[OPEN, SAMPLED]** `OB1EE3Rest` widened by the `A0.t2_20_50` wall: an E/E pair outside the P / M class has
`ee8_Side` on some side.  Evidence (nopert229 OB1EE8): 0 failures on the 754 OB1EE3 pairs (no fresh run). -/
def OB1EE8Rest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    ¬ (oblX0 x 5 < 1 ∧ 1 < oblX0 x 4) → ¬ (oblX0 x 4 < 1 ∧ 1 < oblX0 x 5) →
    ee8_Side x F ∨ ee8_Side (x ∘ Sym.pi24) (Sym.sym24 F)

theorem ee8_rest_of_ee3 (h : OB1EE3Rest) : OB1EE8Rest := fun x F hC hO hA hA' r r' h1 h2 =>
  (h x F hC hO hA hA' r r' h1 h2).imp Or.inl Or.inl

/-- **Class split (OB1EE8):** `OB1EE8Rest`, `OB1EE7PSigma` and `OB1EE6PMRim` give `OB1EE5Close` (as
`ob1ee5Close_of_ee7`, with the widened rest Prop). -/
theorem ob1ee5Close_of_ee8 (hE : OB1EE8Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) : OB1EE5Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases hP : oblX0 x 5 < 1 ∧ 1 < oblX0 x 4
  · obtain ⟨h5, h4⟩ := hP
    rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g | g | g
    · rcases ee7_pSide_of_rim F hC h5 h4 ((hS x F hC hO1 hA hA' r r').1 h5 h4) g with p | p | p
      · exact Or.inl (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inl (Or.inr p)
    · exact Or.inr (Or.inl (Or.inl g))
    · exact Or.inl (Or.inr g)
    · exact Or.inr (Or.inr g)
  by_cases hM : oblX0 x 4 < 1 ∧ 1 < oblX0 x 5
  · obtain ⟨h4, h5⟩ := hM
    have h5' : oblX0 (x ∘ Sym.pi24) 5 < 1 := by rw [o5]; exact h4
    have h4' : 1 < oblX0 (x ∘ Sym.pi24) 4 := by rw [o4]; exact h5
    rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g | g | g
    · rcases ee7_pSide_of_rim _ hC' h5' h4' ((hS x F hC hO1 hA hA' r r').2 h4 h5) g with p | p | p
      · exact Or.inr (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inr (Or.inr p)
    · exact Or.inl (Or.inl (Or.inl g))
    · exact Or.inr (Or.inr g)
    · exact Or.inl (Or.inr g)
  exact hE x F hC hO1 hA hA' r r' hP hM

/-- **The OB1 frontier (OB1EE8):** `ee7_frontier_openOB1` with `OB1EE8Rest` in place of `OB1EE3Rest`. -/
theorem ee8_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE8Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLs : OB1VE6Ls) (hVTl : OB1VE6Tail)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW hM1 hM2 (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee8 hE hS hR))
    (ve4_0536_of_parts (ve6_fac_of_parts (ve5_rim_of_B2 (ve6_rimB2_of_Ls hLs)) (ve6_L_of_Ls hLs) hVTl)
      (ve5_rim_of_B2 (ve6_rimB2_of_Ls hLs)) hVT)

/-! ## The end germ as letters at `t2W x l*` -/

/-- **End-germ letters** at `w* = t2W x l*` (`l* = 1` if `a₅ ≤ 1`, else `1 / a₅`): the rim letters `ob1eek_RimHyp`
(facet `8`, `z₁ < z₂`, `z₄ < z₃`, non-ties `z₁ ≠ z₆`, `z₂ ≠ z₅`, `z₃ ≠ z₅`), the key `B0KeyEE` (`z₆ < z₄`, and
`z₃ < z₅` if `a₅ > 1`), and rim vertex `5` not a local minimum (automatic if `a₅ > 1`). -/
def ee8_GermLet (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ob1eek_RimHyp x F ∧ B0KeyEE x ∧
    (1 < oblX0 x 5 ∨ ⟪x 2, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫ ∨ ⟪x 3, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫)

theorem ee8_endGerm_of_let (F : S0xFac 9 s0x_S24 x) (h : ee8_GermLet x F) : B0EndGermEE x F :=
  ob1eek_endGerm_of_rim F h.1 h.2.1 h.2.2

/-- On an `a₅ ≤ 1` side the facet-`8` letter of `ob1eek_RimHyp` is `σ < 1` (`w* = x₅ - x₀`, `346` endpoint law). -/
theorem ee8_N8_w_iff (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 ≤ 1) {σ τ : ℝ} (hτ : 0 < τ)
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) : 0 < ⟪F.N 8, ob1eek_w x⟫ ↔ σ < 1 := by
  have hl : ob1ee_lStar x = 1 := by unfold ob1ee_lStar; simp [ha5]
  change 0 < ⟪F.N 8, t2W x (ob1ee_lStar x)⟫ ↔ σ < 1
  rw [hl]; exact ob1eek_N8_t2W_one F hτ hdec

/-- The two `B0.t2_20_50` closers of a side: the end germ at `l*` or the germ right of the `46` crossing. -/
def ee8_B0Close (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := B0EndGermEE x F ∨ B0At46 x F

theorem ee8_side_of_B0 (F : S0xFac 9 s0x_S24 x) (h : ee8_B0Close x F) : ee8_Side x F := by
  rcases h with g | g
  · exact Or.inl (Or.inr (Or.inl g))
  · exact Or.inl (Or.inl g)

/-! ## The sharp class Props (only the `B0.t2_20_50` closers) -/

/-- **[OPEN, SAMPLED] Class `O`** (`a₄, a₅ ≤ 1`): `ee8_B0Close` on some side.  `B0At46` is needed: on the exact pair
`r61s107_nb40_k0_e7e-03` (`a₄ = 0.929`, `a₅ = 0.9994`) neither side has the end germ (nopert229 OB1EE3, OB1EE8). -/
def OB1EE8O : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    oblX0 x 4 ≤ 1 → oblX0 x 5 ≤ 1 → ee8_B0Close x F ∨ ee8_B0Close (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN, SAMPLED] Class `MM`** (`a₄, a₅ > 1`, non-empty although Carbon A102 Thm 3.1 says it is empty):
`ee8_B0Close` on some side (on the samples the end germ alone; the letters form `ee8_GermLet` fails on one exact pair,
`r61s82_nb18_k0_e5e-03`, whose germ side has the `rForm` order `4 < 6 < 1 < 3 < 5 < 2`, key `z₆ < z₄` false). -/
def OB1EE8MM : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    1 < oblX0 x 4 → 1 < oblX0 x 5 → ee8_B0Close x F ∨ ee8_B0Close (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN, SAMPLED] Class `Edge`** (one of `a₄, a₅` equal to `1`, the other `> 1`): `ee8_B0Close` on some side. -/
def OB1EE8Edge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 4 = 1 ∧ 1 < oblX0 x 5) ∨ (oblX0 x 5 = 1 ∧ 1 < oblX0 x 4) →
    ee8_B0Close x F ∨ ee8_B0Close (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **Class split of `OB1EE8Rest`:** outside the P / M class a pair is `O`, `MM` or `Edge`. -/
theorem ee8_rest_of_classes (hO : OB1EE8O) (hMM : OB1EE8MM) (hEd : OB1EE8Edge) : OB1EE8Rest := by
  intro x F hC hO1 hA hA' r r' hP hM
  rcases le_or_gt (oblX0 x 4) 1 with h4 | h4 <;> rcases le_or_gt (oblX0 x 5) 1 with h5 | h5
  · exact (hO x F hC hO1 hA hA' r r' h4 h5).imp (ee8_side_of_B0 F) (ee8_side_of_B0 _)
  · have e4 : oblX0 x 4 = 1 := le_antisymm h4 (not_lt.mp fun h => hM ⟨h, h5⟩)
    exact (hEd x F hC hO1 hA hA' r r' (Or.inl ⟨e4, h5⟩)).imp (ee8_side_of_B0 F) (ee8_side_of_B0 _)
  · have e5 : oblX0 x 5 = 1 := le_antisymm h5 (not_lt.mp fun h => hP ⟨h, h4⟩)
    exact (hEd x F hC hO1 hA hA' r r' (Or.inr ⟨e5, h4⟩)).imp (ee8_side_of_B0 F) (ee8_side_of_B0 _)
  · exact (hMM x F hC hO1 hA hA' r r' h4 h5).imp (ee8_side_of_B0 F) (ee8_side_of_B0 _)

/-- **The OB1 frontier with the class Props:** `ee8_frontier_openOB1` with `OB1EE8Rest` from `OB1EE8O`, `OB1EE8MM`,
`OB1EE8Edge`. -/
theorem ee8_frontier_openOB1_cls (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hO : OB1EE8O) (hMM : OB1EE8MM) (hEd : OB1EE8Edge) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLs : OB1VE6Ls)
    (hVTl : OB1VE6Tail) (hVT : OB1VE4Tie) : OpenOB1 :=
  ee8_frontier_openOB1 hT hW hM1 hM2 (ee8_rest_of_classes hO hMM hEd) hS hR hLs hVTl hVT

end Minimality.T24.Cell
