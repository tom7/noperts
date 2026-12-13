module

public import Minimality.GlueChain
public import Minimality.FootView012b
public import Minimality.Type24ChamberAssembly
public import Minimality.Type24CornerOpen

/-!
# HT231 (`A318` G14): Geometric Chain Assembly over `CoreRestDomain`

Defines the geometric box predicates (`BoxL1`, `BoxL2`, `BoxL3`, `BoxL1a`, `BoxL1b`, and `pi24` mirrors
`BoxR1`, `BoxR2`, `BoxR3`, `BoxR1a`, `BoxR1b`) and the named `CoreRestDomain`-restricted tail/glue
predicates (`ChainGlueG0a`, `ChainGlueG9_126up`, `ChainTailG10`, `ChainTailG11`, `ChainTailG12`,
`ChainTailG13`), and proves:

- `coreRest_of_tails`:
  `ChainGlueG0a → ChainGlueG9_126up → ChainTailG10 → ChainTailG11 → ChainTailG12 → ChainTailG13 → CoreRest`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain

namespace Minimality.ChainAssembly

/-! ### 1. Geometric box predicates (`A318` Section 2) -/

/-- Closed box `cl(L1)`: `n_4 · V ≤ 0 ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Box `L2` (closed in `n_4`, open in `n_7`): `n_4 · V ≤ 0 ∧ 0 < n_7 · V`. -/
@[expose] public def BoxL2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ 0 < ⟪F.N 7, V012 x⟫

/-- Box `L3` (open in `n_4`, closed in `n_7`): `0 < n_4 · V ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Sub-box `cl(L1a)`: `BoxL1` with `h4 > 1 ∧ h3 > 1` (`1 < Yf x 4 0 + Yf x 4 1` and `1 < Yf x 3 0 + Yf x 3 1`). -/
@[expose] public def BoxL1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1

/-- Residual sub-box `cl(L1b)`: `BoxL1` outside `L1a`. -/
@[expose] public def BoxL1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1)

/-- `pi24` mirror box `cl(R1)`. -/
@[expose] public def BoxR1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R2`. -/
@[expose] public def BoxR2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL2 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R3`. -/
@[expose] public def BoxR3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL3 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1a)`. -/
@[expose] public def BoxR1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1a (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1b)`. -/
@[expose] public def BoxR1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1b (x ∘ pi24) (sym24 F)

/-! ### 2. Named glue & hypothesis tail `Prop`s (`A318` / `A320`) -/

/-- **Glue `[G0a]` `(U,U)` exclusion:** on `CoreRestDomain`, neither `(x, F)` nor `(x ∘ pi24, sym24 F)`
can lie in the strict `(U,U)` quadrant `0 < ⟪N 4, V012⟫ ∧ 0 < ⟪N 7, V012⟫`. -/
@[expose] public def ChainGlueG0a : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    ¬ (0 < ⟪F.N 4, V012 x⟫ ∧ 0 < ⟪F.N 7, V012 x⟫) ∧
    ¬ (0 < ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫)

/-- **Glue `[G9]` `016, 126`-UP bridge (`G12a` + `A320` Flagged Extra 2):**
on `CoreRestDomain ∩ BoxL1a ∩ BoxR1a` with `LC126Fail ∨ LC126Tie`, `016` (`N 1`) and `126` (`N 5`)
are strictly UP at both `V025 x` and `V025 (x ∘ pi24)`. -/
@[expose] public def ChainGlueG9_126up : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
    0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫

/-- **`[G10]` Residual R-I tail (`cl(L1a) ∩ cl(R1a)`):**
no `CoreRestDomain` point in `BoxL1a ∩ BoxR1a` survives `LC126`, `LC025_02`, and `LC046_06`. -/
@[expose] public def ChainTailG10 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (LC025Fail x F ∨ LC025Tie x F) →
    (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) → False

/-- **`[G11]` Dominant tail (`L2 ∩ R2`):**
no `CoreRestDomain` point in `BoxL2 ∩ BoxR2` survives `LC126`. -/
@[expose] public def ChainTailG11 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-- **`[G12]` Asymmetric box (`(L1 ∩ R2) ∪ (L2 ∩ R1)`):**
no `CoreRestDomain` point in `(BoxL1 ∩ BoxR2) ∪ (BoxL2 ∩ BoxR1)` survives `LC126`. -/
@[expose] public def ChainTailG12 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    ((BoxL1 x F ∧ BoxR2 x F) ∨ (BoxL2 x F ∧ BoxR1 x F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-- **`[G13]` `L3 / R3 / L1b / R1b` & `R-III` tail:**
no `CoreRestDomain` point in `BoxL3 ∪ BoxR3 ∪ BoxL1b ∪ BoxR1b` survives `LC012`, `LC016`, `LC126`. -/
@[expose] public def ChainTailG13 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (BoxL3 x F ∨ BoxR3 x F ∨ BoxL1b x F ∨ BoxR1b x F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-! ### 3. `[G14]` Final assembly: `coreRest_of_tails` -/

/-- **A318 `[G14]` Assembly (`coreRest_of_tails`):**
From the named geometric glue/tail `Prop`s (`ChainGlueG0a`, `ChainGlueG9_126up`,
`ChainTailG10`, `ChainTailG11`, `ChainTailG12`, `ChainTailG13`), `CoreRest` holds. -/
public theorem coreRest_of_tails
    (hG0a : ChainGlueG0a) (hG9_126up : ChainGlueG9_126up)
    (hG10 : ChainTailG10) (hG11 : ChainTailG11)
    (hG12 : ChainTailG12) (hG13 : ChainTailG13) :
    CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hCR : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hLex : Gen.LexAny F
  · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hLex
  · by_cases hLex' : Gen.LexAny (sym24 F)
    · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) (lexAny_sym F hLex')
    · by_cases hFC' : FacetCellF (sym24 F)
      · refine isRupert_of_comp_pi24 ?_
        obtain ⟨tf, uf, htf, hnb⟩ := hFC'
        let fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ := fun i =>
          { toFun := fun v => (sym24 F).f i v
            linear := (innerSL ℝ ((sym24 F).N i)).toLinearMap
            map_vadd' := fun p v => by
              have h1 := (sym24 F).hN i (v +ᵥ p) p
              simp only [vadd_eq_add, add_sub_cancel_right] at h1
              change (sym24 F).f i (v + p) = ⟪(sym24 F).N i, v⟫ + (sym24 F).f i p
              linarith }
        exact isRupert_of_facetCell24 fs
          (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩) ⟨tf, uf, htf, hnb⟩
      · exfalso
        have hFC : ¬ FacetCellF F := hH.1.2.1
        have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
        have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
            t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
          simp only [Function.comp_apply, pi24]
          change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
          rw [hx3]; abel
        have hFail012 : LC012Fail x F ∨ LC012Tie x F := by
          rcases lc012_or_fail_core hO hs ht hx3 hFC with h1 | h1 | h1 | h1
          · exact absurd h1 hL
          · exact absurd h1 hLex
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
          rcases lc012_or_fail_core hO' ht hs hx3' hFC' with h1 | h1 | h1 | h1
          · exact absurd (lcTriAny_sym F h1) hL
          · exact absurd h1 hLex'
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail126 : LC126Fail x F ∨ LC126Tie x F := by
          rcases lc126_or_fail_core hO hs ht hx3 with h1 | h1 | h1
          · exact absurd h1 hL
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨hUU, hUU'⟩ := hG0a x F s t hCR
        obtain ⟨hBoxL, hBoxR⟩ := G1_joint_box_split hUU hUU'
        rcases hBoxL with hL1 | hL2 | hL3
        · rcases hBoxR with hR1 | hR2 | hR3
          · by_cases ha : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
            · by_cases ha' : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧
                  1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
              · have hL1a : BoxL1a x F := ⟨hL1, ha⟩
                have hR1a : BoxR1a x F := ⟨hR1, ha'⟩
                obtain ⟨hf1, hf5, hf1', hf5'⟩ := hG9_126up x F s t hCR hL1a hR1a hFail126
                have hFail025 : LC025Fail x F ∨ LC025Tie x F := by
                  rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with h1 | h1 | h1 | h1
                  · exact absurd h1 hL
                  · exact absurd h1 hLex
                  · exact Or.inl h1
                  · exact Or.inr h1
                have hFail046 : LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
                  rcases G0c_lc046_or_fail hO' hs ht hx3 hFC' hf1' hf5' with h1 | h1 | h1 | h1
                  · exact absurd (lcTriAny_sym F h1) hL
                  · exact absurd h1 hLex'
                  · exact Or.inl h1
                  · exact Or.inr h1
                exact hG10 x F s t hCR hL1a hR1a hFail126 hFail025 hFail046
              · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inr ⟨hR1, ha'⟩))) hFail012 hFail012' hFail126
            · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inl ⟨hL1, ha⟩))) hFail012 hFail012' hFail126
          · exact hG12 x F s t hCR (Or.inl ⟨hL1, hR2⟩) hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · rcases hBoxR with hR1 | hR2 | hR3
          · exact hG12 x F s t hCR (Or.inr ⟨hL2, hR1⟩) hFail126
          · exact hG11 x F s t hCR hL2 hR2 hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · exact hG13 x F s t hCR (Or.inl hL3) hFail012 hFail012' hFail126

end Minimality.ChainAssembly
