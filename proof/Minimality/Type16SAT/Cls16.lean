module

public import Minimality.Type16GenA
public import Minimality.Type16NF
public import Minimality.Type16M
public import Minimality.Type29SAT.Mir
public import Minimality.Type29SAT.Ent2
public import Minimality.Type29SAT.Nf

@[expose] public section

/-!
# Type 16: the statement of the one SAT core, `Core16One`

* `br16`, `C16`: the brackets, and the chirality bracket `C = [3056]`; their images under `sigma16` and the mirror.
* `CaseT16 y`: the edge `y 1 - y 6` is not orthogonal to both `y 0 - y 3` and `y 0 - y 6`.
* `ZShape16 y F`: the 18 shape entries of the stratum `Z` vanish: the seven brackets
  `[0 1 5 | 3 6]`, `[0 1 6 | 3 5]`, `[1 2 5 | 3 6]`, `[1 2 6 | 3 5]`, `[2 3 6 | 1 5]`, `[3 4 6 | 1 5]`, `[3 4 5 | 1 6]`
  (`det3 (y b - y a) (y c - y a) (y p - y q)`), the two mixed products `det3 (d15) (d36) (N B)`, `det3 (d16) (d35) (N B)`, the
  eight facet equations `<N A, y1 - y6>`, `<N D, y1 - y4>`, `<N D, y1 - y5>`, `<N D, y4 - y5>`, `<N F, y0 - y3>`,
  `<N F, y0 - y6>`, `<N F, y3 - y6>`, `<N G, y3 - y5>` (facets `A .. H = 0 .. 7`), and the determinant of the normals
  `N C`, `N D`, `N F`.
* `sigFac F`: the facet family of `y ∘ sigma16` obtained from a facet family `F` of `y` by the facet permutation `tau16`
  (`sigma16 = (0 6)(1 2)` maps the facets `A B C D E F G H` to `B A G D E H C F`).
* `OnPL16 y F`: `y` is on `Z`, not in `CaseT16`, and `C * [0134] ≤ 0`.  Such a solid is Rupert by hand
  (`isRupert_PL_le`, `Main16.lean`).
* `Core16One`: every other solid with `0 < C` and `0 ≤ [0126]` is Rupert.  Proved in `LinkONEH.lean` from one LRAT certificate.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT

namespace Minimality.H16.SAT

/-- The bracket `[a b c d] = det3 (y b - y a) (y c - y a) (y d - y a)`. -/
noncomputable def br16 (y : Fin 7 → ℝ³) (a b c d : Fin 7) : ℝ :=
  det3 (y b - y a) (y c - y a) (y d - y a)

/-- The chirality bracket `[3056]`. -/
noncomputable def C16 (y : Fin 7 → ℝ³) : ℝ := br16 y 3 0 5 6

theorem C16_sigma (y : Fin 7 → ℝ³) : C16 (y ∘ sigma16) = - C16 y := by
  simp only [C16, br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply]
  simp [Matrix.cons_val]
  ring

theorem b1_sigma (y : Fin 7 → ℝ³) : br16 (y ∘ sigma16) 0 1 2 6 = br16 y 0 1 2 6 := by
  simp only [br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply]
  simp [Matrix.cons_val]
  ring

theorem b2_sigma (y : Fin 7 → ℝ³) : br16 (y ∘ sigma16) 0 1 3 4 = - br16 y 2 3 4 6 := by
  simp only [br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply]
  simp [Matrix.cons_val]
  ring

theorem b3_sigma (y : Fin 7 → ℝ³) : br16 (y ∘ sigma16) 1 2 3 4 = - br16 y 1 2 3 4 := by
  simp only [br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply]
  simp [Matrix.cons_val]
  ring

theorem b4_sigma (y : Fin 7 → ℝ³) : br16 (y ∘ sigma16) 2 3 4 6 = - br16 y 0 1 3 4 := by
  simp only [br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply]
  simp [Matrix.cons_val]
  ring

theorem C16_mir (y : Fin 7 → ℝ³) : C16 (fun i => mir (y i)) = - C16 y := mir_br _ _ _ _
theorem br16_mir (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    br16 (fun i => mir (y i)) a b c d = - br16 y a b c d := mir_br _ _ _ _

/-- `x 1 - x 6` is not orthogonal to both `x 0 - x 3` and `x 0 - x 6`. -/
def CaseT16 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0 - x 3, x 1 - x 6⟫ ≠ 0 ∨ ⟪x 0 - x 6, x 1 - x 6⟫ ≠ 0

/-- The mirror image has the same inner products. -/
theorem caseT16_mir (y : Fin 7 → ℝ³) : CaseT16 (fun i => mir (y i)) ↔ CaseT16 y := by
  simp only [CaseT16, ← mir_sub, mir_inner]

/-- The 18 shape entries of `Z` vanish (`F.N t` the normal of facet `t`). -/
def ZShape16 (y : Fin 7 → ℝ³) (F : S0xFac 8 Minimality.V2.fIdx y) : Prop :=
  det3 (y 1 - y 0) (y 5 - y 0) (y 3 - y 6) = 0 ∧ det3 (y 1 - y 0) (y 6 - y 0) (y 3 - y 5) = 0 ∧
  det3 (y 1 - y 5) (y 3 - y 6) (F.N 1) = 0 ∧ det3 (y 1 - y 6) (y 3 - y 5) (F.N 1) = 0 ∧
  ⟪F.N 0, y 1 - y 6⟫ = 0 ∧ ⟪F.N 3, y 1 - y 4⟫ = 0 ∧ ⟪F.N 3, y 1 - y 5⟫ = 0 ∧ ⟪F.N 3, y 4 - y 5⟫ = 0 ∧
  ⟪F.N 5, y 0 - y 3⟫ = 0 ∧ ⟪F.N 5, y 0 - y 6⟫ = 0 ∧
  det3 (y 2 - y 1) (y 5 - y 1) (y 3 - y 6) = 0 ∧ det3 (y 2 - y 1) (y 6 - y 1) (y 3 - y 5) = 0 ∧
  ⟪F.N 5, y 3 - y 6⟫ = 0 ∧ ⟪F.N 6, y 3 - y 5⟫ = 0 ∧
  det3 (y 3 - y 2) (y 6 - y 2) (y 1 - y 5) = 0 ∧ det3 (y 4 - y 3) (y 6 - y 3) (y 1 - y 5) = 0 ∧
  det3 (y 4 - y 3) (y 5 - y 3) (y 1 - y 6) = 0 ∧ det3 (F.N 2) (F.N 3) (F.N 5) = 0

/-- The mirror image has the same zero entries. -/
theorem zShape16_mir (y : Fin 7 → ℝ³) (F : S0xFac 8 Minimality.V2.fIdx y) :
    ZShape16 (fun i => mir (y i)) (mirFac F) ↔ ZShape16 y F := by
  simp only [ZShape16, mirFac, ← mir_sub, mir_det3, mir_inner, neg_eq_zero]

/-- The facet permutation induced by `sigma16`. -/
def tau16 : Fin 8 → Fin 8 := ![1, 0, 6, 3, 4, 7, 2, 5]

theorem mem_fIdx_sigma16 : ∀ (t : Fin 8) (i : Fin 7),
    i ∈ Minimality.V2.fIdx t ↔ sigma16 i ∈ Minimality.V2.fIdx (tau16 t) := by decide

/-- The facet family of `y ∘ sigma16` from a facet family of `y`. -/
def sigFac {y : Fin 7 → ℝ³} (F : S0xFac 8 Minimality.V2.fIdx y) : S0xFac 8 Minimality.V2.fIdx (y ∘ sigma16) where
  f := fun t => F.f (tau16 t)
  N := fun t => F.N (tau16 t)
  hN := fun t => F.hN (tau16 t)
  zero := fun t i hi => F.zero (tau16 t) (sigma16 i) ((mem_fIdx_sigma16 t i).1 hi)
  neg := fun t i hi => F.neg (tau16 t) (sigma16 i) (fun h => hi ((mem_fIdx_sigma16 t i).2 h))

/-- The part of `Z` that the Slide Lemma and the residue leaves close: on `Z`, not in `CaseT16`, and `C * [0134] ≤ 0`. -/
def OnPL16 (y : Fin 7 → ℝ³) (F : S0xFac 8 Minimality.V2.fIdx y) : Prop :=
  ZShape16 y F ∧ ¬ CaseT16 y ∧ C16 y * br16 y 0 1 3 4 ≤ 0

theorem onPL16_mir (y : Fin 7 → ℝ³) (F : S0xFac 8 Minimality.V2.fIdx y) :
    OnPL16 (fun i => mir (y i)) (mirFac F) ↔ OnPL16 y F := by
  simp only [OnPL16, zShape16_mir, caseT16_mir, C16_mir, br16_mir, neg_mul_neg]

/-- The statement of the single core: with `0 < C` and `0 ≤ [0126]` (free by `sigma16`), off `OnPL16` and off its `sigma16`
image, every solid is Rupert. -/
def Core16One : Prop :=
  ∀ {y : Fin 7 → ℝ³} (F : S0xFac 8 Minimality.V2.fIdx y), 0 < C16 y → 0 ≤ br16 y 0 1 2 6 →
    ¬ OnPL16 y F → ¬ OnPL16 (y ∘ sigma16) (sigFac F) → IsRupert (univ.image y)

end Minimality.H16.SAT
