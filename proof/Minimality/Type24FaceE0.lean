module

public import Minimality.Type24FaceU
public import Minimality.Type24CorePieces9

/-!
# Type24FaceE0: the depth classes at the start `E₀` of the wall `A2.t7_32_62`, branch `b₃ ≤ 1` (FACEE0)

nopert229 notes/OB1-EXHAUST.md, section FACEE0 (the mirror of FACEU).  On `b₃ ≤ 1` (`CbarIn`) the facet-only face
of `A2.t7_32_62` starts at `E₀ = x₃ - x₂` (`φ₁(E₀) ≥ 0`, and `φ₄(E₀) > 0` by `phi4_E0_pos`), and the `016` corner
`u = cp_wL x` lies on the segment `[E₀, x₃ - x₆]` of the core wall `Cp.t7_32_36` (parameter `1 - b₃`).

* `faceE0_germs`: the germs of `A2` at `E₀` (`Z, T56, T53, R3, R5, QD0`) give `¬ A236E x F ∨ FaceE0High x`
  (exhaustive; the residue "`z₀` high at `E₀`" is stated with weak inequalities, so ties land in it).
* The `Cp.t7_32_36` germs: at `u` (`R4a`, `Type24CorePieces6`) and at `w₄ = cpw4 x F`, the zero of `φ₄` on
  `[E₀, x₃ - x₆]` (`not_wallE_Cp_t7_of_w4`, falling towards `E₀`).
* `P1-Z` in its two-wall form (`not_wallE_A2t7_A2t5_of_P1Z`, `Type24CorePieces8`).
* `faceE0_cover`: `¬ A236E ∨ ¬ WallE Cp.t7_32_36 ∨ ¬ (WallE A2.t7 ∧ WallE A2.t5) ∨ FaceE0Crown x F`;
  `faceE0Crown_of_allWallE`, `holeLeaf_faceE0Crown`, `_twin`: a hole point on the branch is in the residue.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## The `A2` germs at `E₀` -/

/-- **The residue at `E₀`:** none of the `A2` germ lemmas at `E₀ = x₃ - x₂` applies: `z₁ ≤ z₀`, not both of
`z₅, z₆` above `z₀`, not both of `z₅, z₃`, not `z₆ < z₃ < z₅`, not `z₃ < z₆ < z₁`, and not (`Q > 0` with
`z₃, z₆` above `z₀`) (all at `E₀`). -/
def FaceE0High (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 1 - x 0, x 3 - x 2⟫ ≤ 0 ∧
  (⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 6 - x 0, x 3 - x 2⟫ ≤ 0) ∧
  (⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 3 - x 0, x 3 - x 2⟫ ≤ 0) ∧
  (⟪x 3 - x 6, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 5 - x 3, x 3 - x 2⟫ ≤ 0) ∧
  (⟪x 6 - x 3, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 1 - x 6, x 3 - x 2⟫ ≤ 0) ∧
  (⟪a236Q x, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 3 - x 0, x 3 - x 2⟫ ≤ 0 ∨ ⟪x 6 - x 0, x 3 - x 2⟫ ≤ 0)

/-- **FaceE0 germs (exhaustive by trichotomy):** on `CbarIn`, `b₃ ≤ 1`, either `A236E` fails (one of the six
germs of `A2` at `E₀` applies; `φ₄(E₀) > 0` is `phi4_E0_pos`) or the depths at `E₀` are in `FaceE0High`. -/
theorem faceE0_germs (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hb3 : oblX2 x 3 ≤ 1) :
    ¬ A236E x F ∨ FaceE0High x := by
  have hN4 := (phi4_E0_pos F hC hb3).le
  by_cases hE : A236E x F
  · right
    refine ⟨le_of_not_gt fun h => not_a236E_of_Z_at_E0 F hb3 hN4 h hE, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hc; push Not at hc
      refine hE.2.1 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
      fin_cases j
      · exact hc.1
      · exact hc.2
    · by_contra hc; push Not at hc; exact not_a236E_of_T53_at_E0 F hb3 hN4 hc.1 hc.2 hE
    · by_contra hc; push Not at hc; exact not_a236E_of_R3_at_E0 F hb3 hN4 hc.1 hc.2 hE
    · by_contra hc; push Not at hc
      refine hE.2.2.2.2.1 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
      fin_cases j
      · exact hc.1
      · exact hc.2
    · by_contra hc; push Not at hc; exact not_a236E_of_QD0_at_E0 F hb3 hN4 hc.1 hc.2.1 hc.2.2 hE
  · exact Or.inl hE

/-! ## The `Cp.t7_32_36` germ at `w₄` (zero of `φ₄` on `[E₀, x₃ - x₆]`) -/

/-- `φ₄(x₃ - x₆) < 0`: facet `4 = 046` contains `x₆`, not `x₃`. -/
theorem N4_x3_x6_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 3 - x 6⟫ < 0 := by
  rw [← F.hN 4 (x 3) (x 6), F.zero 4 6 (by decide), sub_zero]
  exact F.neg 4 3 (by decide)

/-- The parameter of the zero of `φ₄` on the `Cp.t7` segment `[x₃ - x₂, x₃ - x₆]`. -/
noncomputable def lW4 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 4, x 3 - x 2⟫ / (⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 3 - x 6⟫)

/-- `w₄`: the point of `[x₃ - x₂, x₃ - x₆]` where `φ₄` vanishes. -/
noncomputable def cpw4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (1 - lW4 F) • (x 3 - x 2) + lW4 F • (x 3 - x 6)

theorem lW4_mem (F : S0xFac 9 s0x_S24 x) (hN4 : 0 < ⟪F.N 4, x 3 - x 2⟫) : 0 < lW4 F ∧ lW4 F < 1 := by
  have h1 := N4_x3_x6_neg F
  have hd : 0 < ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 3 - x 6⟫ := by linarith
  refine ⟨div_pos hN4 hd, (div_lt_one hd).2 (by linarith)⟩

theorem cpw4_N4 (F : S0xFac 9 s0x_S24 x) (hN4 : 0 < ⟪F.N 4, x 3 - x 2⟫) : ⟪F.N 4, cpw4 x F⟫ = 0 := by
  have h1 := N4_x3_x6_neg F
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 3 - x 6⟫ ≠ 0 := by linarith
  rw [cpw4, inner_add_right, real_inner_smul_right, real_inner_smul_right, lW4]
  field_simp
  ring

/-- **Cp.t7 germ at `w₄`:** with `φ₄(E₀) > 0`, the facets `-φ₀, -φ₁, -φ₂` positive at `w₄` and a crown-free strict
depth 4-cycle `(z₀, z₅, z₂, z₆)` at `w₄` (rim of `Cp`), the core wall `Cp.t7_32_36` is certified (`φ₄` vanishes at
`w₄` and is positive towards `E₀`). -/
theorem not_wallE_Cp_t7_of_w4 (F : S0xFac 9 s0x_S24 x) (hN4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h0 : 0 < ⟪-F.N 0, cpw4 x F⟫) (h1 : 0 < ⟪-F.N 1, cpw4 x F⟫) (h2 : 0 < ⟪-F.N 2, cpw4 x F⟫)
    (hdep : CpDepthOK ⟪x 0, cpw4 x F⟫ ⟪x 5, cpw4 x F⟫ ⟪x 2, cpw4 x F⟫ ⟪x 6, cpw4 x F⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  obtain ⟨hl0, hl1⟩ := lW4_mem F hN4
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cellC'.r i)) (w := cpw4 x F) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  change 0 < ⟪_, cpw4 x F⟫ ∨ (⟪_, cpw4 x F⟫ = 0 ∧ 0 < ⟪_, x 3 - x 2⟫)
  rcases i with t | j
  · fin_cases t
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨cpw4_N4 F hN4, hN4⟩
  · exact Or.inl (hr j)

/-! ## The combined FaceE0 cover and the hole -/

/-- The letters of the `Cp.t7` germ at `w₄` (`not_wallE_Cp_t7_of_w4`; `φ₄(E₀) > 0` is automatic on the branch). -/
def CpW4Germ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪-F.N 0, cpw4 x F⟫ ∧ 0 < ⟪-F.N 1, cpw4 x F⟫ ∧ 0 < ⟪-F.N 2, cpw4 x F⟫ ∧
  CpDepthOK ⟪x 0, cpw4 x F⟫ ⟪x 5, cpw4 x F⟫ ⟪x 2, cpw4 x F⟫ ⟪x 6, cpw4 x F⟫

/-- The hypotheses of `P1-Z` (`not_wallE_A2t7_A2t5_of_P1Z`). -/
def P1ZHyp (x : Fin 7 → ℝ³) : Prop :=
  0 < omega4 x ∧ t0_nB x < t0_nC x ∧ ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫ ∧
  ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 ∧
  (⟪x 6 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨ ⟪x 6 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫)

/-- The hypotheses of the `C.t1_01_61` interior window (`not_wallE_C_t1_of_window`). -/
def CWinHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < omega3 x ∧ 0 < omega5 x ∧ 0 ≤ t0_nC x ∧ ∃ l : ℝ,
    1 / (omega5 x + 1) < l ∧ l < omega3 x / (omega3 x + 1) ∧
    0 < ⟪F.N 6, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫ ∧
    0 < ⟪F.N 8, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫ ∧
    Rim5OK ⟪x 0, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫ ⟪x 5, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫
      ⟪x 2, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫ ⟪x 3, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫
      ⟪x 6, (1 - l) • (x 0 - x 1) + l • (x 6 - x 1)⟫

/-- The hypotheses of the `P.t5_21_61` interior window (`not_wallE_P_t5_of_window`). -/
def PWinHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < omega4 x ∧ 0 < omega5 x ∧ 0 ≤ t0_nB x ∧ 0 ≤ t0_nC x ∧ (0 < t0_nB x ∨ 0 < t0_nC x) ∧ ∃ l : ℝ,
    1 / (omega5 x + 1) < l ∧ l < omega4 x / (omega4 x + 1) ∧
    0 < ⟪F.N 6, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ∧
    0 < ⟪F.N 8, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ∧
    Rim5OK ⟪x 0, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ⟪x 4, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫
      ⟪x 6, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ⟪x 2, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫
      ⟪x 5, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫

/-- **The FaceE0 residue:** `FaceE0High`, the `Cp` rim `(z₀, z₅, z₂, z₆)` at `u = cp_wL x` not strict crown-free
(no `R4a`), no `Cp.t7` germ at `w₄`, not `P1-Z`, and neither the `C.t1` nor the `P.t5` window. -/
def FaceE0Crown (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  FaceE0High x ∧ ¬ CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫ ∧
  ¬ CpW4Germ x F ∧ ¬ P1ZHyp x ∧ ¬ CWinHyp x F ∧ ¬ PWinHyp x F

/-- **FaceE0 cover:** on `CbarIn`, `b₃ ≤ 1`: `¬ A236E` (germs of `A2` at `E₀`), or `¬ WallE` of the core wall
`Cp.t7_32_36` (`R4a` at `u`, or the germ at `w₄`), or not both `A2` walls `t7_32_62`, `t5_12_62` (`P1-Z`), or
`¬ WallE` of `C.t1_01_61` or of `P.t5_21_61` (windows), or the residue `FaceE0Crown`. -/
theorem faceE0_cover (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hb3 : oblX2 x 3 ≤ 1) :
    ¬ A236E x F ∨ ¬ WallE_cellCp_t7_32_36 x F ∨
      ¬ (WallE_cellA2_t7_32_62 x F ∧ WallE_cellA2_t5_12_62 x F) ∨ ¬ WallE_cellC_t1_01_61 x F ∨
      ¬ WallE_cellP_t5_21_61 x F ∨ FaceE0Crown x F := by
  rcases faceE0_germs F hC hb3 with h | h
  · exact Or.inl h
  by_cases hu : CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫
  · exact Or.inr (Or.inl (not_wallE_Cp_t7_of_R4a F hC hb3 hu))
  by_cases hw : CpW4Germ x F
  · exact Or.inr (Or.inl (not_wallE_Cp_t7_of_w4 F (phi4_E0_pos F hC hb3) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2))
  by_cases hp : P1ZHyp x
  · exact Or.inr (Or.inr (Or.inl (not_wallE_A2t7_A2t5_of_P1Z F hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2)))
  by_cases hc : CWinHyp x F
  · obtain ⟨h3, h5, hn, l, hl0, hl1, h6, h8, hd⟩ := hc
    exact Or.inr (Or.inr (Or.inr (Or.inl (not_wallE_C_t1_of_window F h3 h5 hn hl0 hl1 h6 h8 hd))))
  by_cases hq : PWinHyp x F
  · obtain ⟨h4, h5, hnB, hnC, hBC, l, hl0, hl1, h6, h8, hd⟩ := hq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (not_wallE_P_t5_of_window F h4 h5 hnB hnC hBC hl0 hl1 h6 h8 hd)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hu, hw, hp, hc, hq⟩))))

/-- **FaceE0 with the core walls empty:** `A236E` and `CoreWallE1` (the 20 core walls of `(x, F)`) on `CbarIn`,
`b₃ ≤ 1` force the residue `FaceE0Crown` (generic in `(x, F)`, so it applies to the `π_24` twin). -/
theorem faceE0Crown_of_coreWallE1 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hb3 : oblX2 x 3 ≤ 1)
    (hA : A236E x F) (hW : CoreWallE1 x F) : FaceE0Crown x F := by
  rcases faceE0_cover F hC hb3 with h | h | h | h | h | h
  · exact absurd hA h
  · exact absurd hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
  · exact absurd ⟨hW.1, hW.2.1⟩ h
  · exact absurd hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
  · exact absurd hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
  · exact h

/-- **FaceE0 on the hole:** a hole point (`OB1`, `CbarIn`) on the branch `b₃ ≤ 1` of `(x, F)` is in the residue
`FaceE0Crown x F`. -/
theorem holeLeaf_faceE0Crown {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hC : CbarIn x) (hb3 : oblX2 x 3 ≤ 1) : FaceE0Crown x F :=
  faceE0Crown_of_coreWallE1 F hC hb3 (holeLeaf_a236E hF hO)
    (coreWallE_of_allWallE2S (holeLeaf_allWallE2S hF)).1

/-- **FaceE0 on the hole, twin side:** the same on the `π_24` twin `(x ∘ π_24, sym24 F)`. -/
theorem holeLeaf_faceE0Crown_twin {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hC : CbarIn x) (hb3 : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) : FaceE0Crown (x ∘ Sym.pi24) (Sym.sym24 F) :=
  faceE0Crown_of_coreWallE1 (Sym.sym24 F) ((Sym.cbarIn_comp_pi24 x).2 hC) hb3 (holeLeaf_a236E_twin hF hO)
    (coreWallE_of_allWallE2S (holeLeaf_allWallE2S hF)).2

end Minimality.T24.Cell
