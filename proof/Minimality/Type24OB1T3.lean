module

public import Minimality.Type24OB1Assembly
public import Minimality.Type24OB1T1

/-!
# Type 24 on `OB1`: the closer split per side and the reduction of `OB1Close` (notes/OB1-ASSEMBLY.md, OB1T3)

`OB1Close` (Type24OB1Assembly) asks: with `CbarIn`, `OB1`, `A236E` and the residue `OB1Residue` on both `π_24` sides,
some closer wall certifies on one side.  The census OB1T3 (nopert229 `tools/genleaves/runs/ob1t3`) shows that on every
sampled residue pair five explicit closing lemmas suffice:

- `P.t7_32_36` level chord (`not_wallE_P_t7_of_chordEnds`; it fails exactly on `T1Open`),
- `B0.t2_20_50` interior (`not_wallE_B0_t2_of_interior`, any `rForm` / apex system; Hydrogen's
  `not_wallE_B0_t2_of_pt7_fail` (apex `(0, 4, -1)`) is one instance),
- `c0164.t3_03_43` single-crown rule at the explicit end `x₄ - x₃` (`not_wallE_c0164t3_of_not_crown06`),
- `P.t7_32_36` left end (`not_wallE_P_t7_of_left_end`),
- `P.t5_21_61` `Rim5OK` germ (`not_wallE_P_t5_of_rim5OK_germ`).

Their hypothesis bundles are the Props `B0t2IntHyp`, `C164EndHyp`, `P7LeftEndHyp`, `P5GermHyp`; a side is *open*
(`OB1SideOpen`) when `T1Open` holds and none of the four bundles does.  Results:

- `ob1_side_split` (generic, `CbarIn` only): `OB1CloseWalls x F ∨ OB1SideOpen x F`.
- `ob1_T1'` (E/E pairs; the corrected T1): `P.t7_32_36` on `x`, or `B0.t2_20_50` on `x` or on the twin, or the
  residual letters `T1Res` (`T1Open` and no `B0.t2` interior point on either side).
- `ob1_T3` (the U side of a U/E pair): `c0164.t3_03_43` at `x₄ - x₃`, or `B0.t2_20_50` interior, or `T3Open`.
- `OB1OpenEmpty` (the remaining open Prop: no residue pair with `A236E` on both sides is open on both sides) and
  `ob1Close_of_openEmpty : OB1OpenEmpty → OB1Close`, `openOB1_of_openEmpty : OB1OpenEmpty → OpenOB1`.

The residue hypotheses are not used by the splits (each closing lemma needs at most `CbarIn`); they enter only
`OB1OpenEmpty`.  That a residue implies one of the bundles is NOT proved here: the bundles live at views off the
`236` arc (OB1-ASSEMBLY section 0), so this is the census claim [SAMPLED] recorded in the notes.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## The four hypothesis bundles -/

/-- Hypotheses of `not_wallE_c0164t3_of_not_crown06`: the `c0164` single-crown rule at the explicit end `x₄ - x₃`
(scalar shape signs `c₃ < c₄`, `b₄ < b₃`, `a₃ < a₄`, `-φ₂(x₄ - x₃) > 0`, distinct adjacent depths, not `Crown_06`). -/
def C164EndHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧ 0 < ⟪-F.N 2, x 4 - x 3⟫ ∧
    ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧ ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
    ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧ ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
    ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤ min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)

theorem not_wallE_c0164t3_of_c164End (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : C164EndHyp x F) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact not_wallE_c0164t3_of_not_crown06 F hC h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- Hypotheses of `not_wallE_B0_t2_of_interior`: an interior point `t2W x l` of `B0.t2_20_50` with the three facet
forms positive and an `rForm` or apex certificate there. -/
def B0t2IntHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ l : ℝ, 0 < l ∧ l < 1 ∧
    0 < ⟪F.N 5, t2W x l⟫ ∧ 0 < ⟪F.N 7, t2W x l⟫ ∧ 0 < ⟪F.N 8, t2W x l⟫ ∧
    ((∃ (i0 : ZMod cellB0.k) (L : ℕ),
        ∀ j : ZMod cellB0.k, 0 < ⟪rForm (fun i => x (cellB0.r i)) i0 L j, t2W x l⟫) ∨
      (∃ (a m : ZMod cellB0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j, t2W x l⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, t2W x l⟫)))

theorem not_wallE_B0_t2_of_b0t2Int (F : S0xFac 9 s0x_S24 x) (h : B0t2IntHyp x F) :
    ¬ WallE_cellB0_t2_20_50 x F := by
  obtain ⟨l, hl0, hl1, h5, h7, h8, hc⟩ := h
  exact not_wallE_B0_t2_of_interior F hl0 hl1 h5 h7 h8 hc

/-- Hypotheses of `not_wallE_P_t7_of_left_end` (closed subwindow `[l_lo, l_hi]`, `z₆ ≤ z₂ < z₀, z₄, z₅` and
`Q2P > 0` at `l_lo`). -/
def P7LeftEndHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ l_lo l_hi : ℝ, l_lo < l_hi ∧ 0 ≤ l_lo ∧ l_hi ≤ 1 ∧ 1 - oblX2 x 3 ≤ l_lo ∧ pt7L4 F ≤ l_lo ∧
    l_hi ≤ oblX6 x 3 ∧ l_hi ≤ (-F.f 2 (x 3)) / (-F.f 2 (x 6)) ∧
    ⟪x 6, pt7W x l_lo⟫ ≤ ⟪x 2, pt7W x l_lo⟫ ∧ ⟪x 2, pt7W x l_lo⟫ < ⟪x 0, pt7W x l_lo⟫ ∧
    ⟪x 2, pt7W x l_lo⟫ < ⟪x 4, pt7W x l_lo⟫ ∧ ⟪x 2, pt7W x l_lo⟫ < ⟪x 5, pt7W x l_lo⟫ ∧
    0 < Q2P x (pt7W x l_lo)

theorem not_wallE_P_t7_of_p7LeftEnd (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : P7LeftEndHyp x F) :
    ¬ WallE_cellP_t7_32_36 x F := by
  obtain ⟨_, _, hw, h0, h1, ht, h4, hc, h2, h62, h20, h24, h25, hQ⟩ := h
  exact not_wallE_P_t7_of_left_end F hC hw h0 h1 ht h4 hc h2 h62 h20 h24 h25 hQ

/-- Hypotheses of `not_wallE_P_t5_of_rim5OK_germ` (a window point `l₀ ∈ (0, 1)` of `P.t5_21_61`, facet forms
positive or zero and rising along `dir = ±(E₁ - E₀)`, `Rim5OK` there). -/
def P5GermHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ (l0 : ℝ) (dir : ℝ³), 0 < l0 ∧ l0 < 1 ∧
    (dir = (x 6 - x 1) - (x 2 - x 1) ∨ dir = -((x 6 - x 1) - (x 2 - x 1))) ∧
    (∀ i : Fin 5, 0 < ⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ ∨
      (⟪(wall_cellP_t5_21_61 F).fac i, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫ = 0 ∧
        0 < ⟪(wall_cellP_t5_21_61 F).fac i, dir⟫)) ∧
    Rim5OK ⟪x 0, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
      ⟪x 4, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
      ⟪x 6, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
      ⟪x 2, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫
      ⟪x 5, (1 - l0) • (x 2 - x 1) + l0 • (x 6 - x 1)⟫

theorem not_wallE_P_t5_of_p5Germ (F : S0xFac 9 s0x_S24 x) (h : P5GermHyp x F) :
    ¬ WallE_cellP_t5_21_61 x F := by
  obtain ⟨_, _, hl0, hl1, hdir, hfac, hdep⟩ := h
  exact not_wallE_P_t5_of_rim5OK_germ F hl0 hl1 hdir hfac hdep

/-! ## The split per side -/

/-- **Open side:** the `P.t7` level chord fails (`T1Open`) and none of the four other closer bundles holds. -/
def OB1SideOpen (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  T1Open x F ∧ ¬ B0t2IntHyp x F ∧ ¬ C164EndHyp x F ∧ ¬ P7LeftEndHyp x F ∧ ¬ P5GermHyp x F

/-- **Closer split per side** (generic in `(x, F)`, `CbarIn` only): one of the five closing lemmas certifies, or the
side is open. -/
theorem ob1_side_split (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    OB1CloseWalls x F ∨ OB1SideOpen x F := by
  rcases ob1_T1_split F hC with h | hT
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  by_cases hB : B0t2IntHyp x F
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (not_wallE_B0_t2_of_b0t2Int F hB)))))))))
  by_cases hE : C164EndHyp x F
  · exact Or.inl (Or.inr (Or.inl (not_wallE_c0164t3_of_c164End F hC hE)))
  by_cases hL : P7LeftEndHyp x F
  · exact Or.inl (Or.inr (Or.inr (Or.inl (not_wallE_P_t7_of_p7LeftEnd F hC hL))))
  by_cases hP : P5GermHyp x F
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (not_wallE_P_t5_of_p5Germ F hP)))))
  exact Or.inr ⟨hT, hB, hE, hL, hP⟩

/-! ## T1' (E/E pairs) and T3 (the U side of U/E pairs) -/

/-- The residual letters of the corrected T1: the `P.t7` level chord fails and `B0.t2_20_50` has no interior
certificate on either `π_24` side. -/
def T1Res (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  T1Open x F ∧ ¬ B0t2IntHyp x F ∧ ¬ B0t2IntHyp (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **T1' (corrected T1, split form):** `P.t7_32_36` (its own twin) or `B0.t2_20_50` on `x` or on the twin closes,
or the residual letters `T1Res` hold.  The `FaceE0Crown` pairs of the census (3 pool pairs with `A236E` on both sides,
the 6 exact T1 counterexamples of OB1T1, and the adversary) never satisfy `T1Res` [SAMPLED]. -/
theorem ob1_T1' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ¬ WallE_cellP_t7_32_36 x F ∨ ¬ WallE_cellB0_t2_20_50 x F ∨
      ¬ WallE_cellB0_t2_20_50 (x ∘ Sym.pi24) (Sym.sym24 F) ∨ T1Res x F := by
  rcases ob1_T1_split F hC with h | hT
  · exact Or.inl h
  by_cases hB : B0t2IntHyp x F
  · exact Or.inr (Or.inl (not_wallE_B0_t2_of_b0t2Int F hB))
  by_cases hB' : B0t2IntHyp (x ∘ Sym.pi24) (Sym.sym24 F)
  · exact Or.inr (Or.inr (Or.inl (not_wallE_B0_t2_of_b0t2Int (Sym.sym24 F) hB')))
  exact Or.inr (Or.inr (Or.inr ⟨hT, hB, hB'⟩))

/-- The residual letters of T3 (U side): neither the explicit `c0164` end rule nor a `B0.t2_20_50` interior
certificate. -/
def T3Open (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ C164EndHyp x F ∧ ¬ B0t2IntHyp x F

/-- **T3 (split form):** `c0164.t3_03_43` at `x₄ - x₃` or `B0.t2_20_50` interior closes, or `T3Open`.  On all 20
U/E pool pairs with `A236E` on both sides the `c0164` end rule holds on the U side; `B0.t2` closes the U side of
`P24861`, whose E side lacks `A236E` [EXACT per point, C++]. -/
theorem ob1_T3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ¬ WallE_cell0164_t3_03_43 x F ∨ ¬ WallE_cellB0_t2_20_50 x F ∨ T3Open x F := by
  by_cases hE : C164EndHyp x F
  · exact Or.inl (not_wallE_c0164t3_of_c164End F hC hE)
  by_cases hB : B0t2IntHyp x F
  · exact Or.inr (Or.inl (not_wallE_B0_t2_of_b0t2Int F hB))
  exact Or.inr (Or.inr ⟨hE, hB⟩)

/-! ## The reduction of `OB1Close` -/

/-- **[OPEN] `OB1OpenEmpty`:** with `CbarIn`, `OB1`, `A236E` and `OB1Residue` on both `π_24` sides, the two sides are
not both open.  Census OB1T3: no sampled pair is open on both sides [SAMPLED]. -/
def OB1OpenEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen x F → OB1SideOpen (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- **T5 (assembly):** `OB1OpenEmpty` gives `OB1Close` (both sides split by `ob1_side_split`). -/
theorem ob1Close_of_openEmpty (h : OB1OpenEmpty) : OB1Close := by
  intro x F hC hO hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases ob1_side_split F hC with hc | ho
  · exact Or.inl hc
  rcases ob1_side_split (Sym.sym24 F) hC' with hc' | ho'
  · exact Or.inr hc'
  exact (h x F hC hO hA hA' r r' ho ho').elim

theorem openOB1_of_openEmpty (h : OB1OpenEmpty) : OpenOB1 :=
  openOB1_of_ob1Close (ob1Close_of_openEmpty h)

end Minimality.T24.Cell
