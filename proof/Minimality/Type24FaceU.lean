module

public import Minimality.Type24A236Regions
public import Minimality.Type24CorePieces8

/-!
# Type24FaceU: the depth classes at the `016` corner `u` of the wall `A2.t7_32_62` (FACEU)

nopert229 notes/OB1-EXHAUST.md, section FACEU.  On the branch `b₃ > 1`, `φ₃(u) > 0` (`u = a2u x`, the start
of the facet-only face of `A2.t7_32_62`), the germ lemmas of `Type24A236Regions` at `u` (`Z`, `B = T53`, `T56`,
`A = QD0`, `R3`, `R5`) close every depth class at `u` except the residue `FaceUHigh` ("`z₀` high at `u`").

* `faceU_germs`: `b₃ > 1`, `φ₃(u) > 0` give `¬ A236E x F ∨ FaceUHigh x` (exhaustive; ties go to the residue,
  which is stated with weak inequalities, so no non-degeneracy hypothesis is needed).

The plane `016` splits the segment `[E₀, E₁]` at `u`: `A2` owns `[u, E₁]`, `0536` owns `[E₀, u]` (same facet signs
except `016`).  So the `0536` wall `cell0536.t7_32_62` (same segment) has germs at `u`, `E₀` and `v₃`:
* `not_wallE_c0536t7_of_u` (crown-free 4-rim `(z₀, z₆, z₃, z₅)` at `u`), `not_wallE_c0536t7_of_E0`,
  `not_wallE_c0536t7_of_v3` (the branch `φ₃(u) ≤ 0`, where the `A2` face is empty).
* `faceU_cover`: `¬ A236E ∨ ¬ WallE_cell0536_t7_32_62 ∨ FaceUCrown` (crown residue at `u`);
  `faceU_cover_E0` adds the germs at `E₀` (`0536` and the core wall `Cp.t7_32_36`, `R4b`), residue `FaceUCrownE0`;
  `faceUCrownE0_of_allWallE`, `holeLeaf_faceUCrownE0`, `_twin`: a hole point on the branch is in that residue.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-- **The residue at the `016` corner `u`:** none of the germ lemmas at `u` applies, i.e. `z₁ ≤ z₀`, not both
of `z₃, z₅` above `z₀`, not both of `z₅, z₆`, not both of `z₃, z₆` unless `b₃ ≤ b₅`, not `z₆ < z₃ < z₅`, not
`z₃ < z₆ < z₁` (all depths at `u`). -/
def FaceUHigh (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 1 - x 0, a2u x⟫ ≤ 0 ∧
  (⟪x 5 - x 0, a2u x⟫ ≤ 0 ∨ ⟪x 3 - x 0, a2u x⟫ ≤ 0) ∧
  (⟪x 5 - x 0, a2u x⟫ ≤ 0 ∨ ⟪x 6 - x 0, a2u x⟫ ≤ 0) ∧
  (oblX2 x 3 ≤ oblX2 x 5 ∨ ⟪x 3 - x 0, a2u x⟫ ≤ 0 ∨ ⟪x 6 - x 0, a2u x⟫ ≤ 0) ∧
  (⟪x 3 - x 6, a2u x⟫ ≤ 0 ∨ ⟪x 5 - x 3, a2u x⟫ ≤ 0) ∧
  (⟪x 6 - x 3, a2u x⟫ ≤ 0 ∨ ⟪x 1 - x 6, a2u x⟫ ≤ 0)

/-- **FaceU germs (exhaustive by trichotomy):** on `b₃ > 1`, `φ₃(u) > 0`, either `A236E` fails (one of the germ
lemmas `Z, B, T56, A, R3, R5` at `u` applies) or the depths at `u` are in the residue `FaceUHigh`. -/
theorem faceU_germs (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F ∨ FaceUHigh x := by
  by_cases hE : A236E x F
  · right
    refine ⟨le_of_not_gt fun h => not_a236E_of_Z_at_u F hb3 hN3 h hE, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hc; push Not at hc; exact not_a236E_of_B F hb3 hc.1 hc.2 hN3 hE
    · by_contra hc; push Not at hc; exact not_a236E_of_T56_at_u F hb3 hN3 hc.1 hc.2 hE
    · by_contra hc; push Not at hc; exact not_a236E_of_A F hb3 hc.1 hc.2.1 hc.2.2 hN3 hE
    · by_contra hc; push Not at hc; exact not_a236E_of_R3_at_u F hb3 hN3 hc.1 hc.2 hE
    · by_contra hc; push Not at hc; exact not_a236E_of_R5_at_u F hb3 hN3 hc.1 hc.2 hE
  · exact Or.inl hE

/-! ## The `0536` side of the `016` corner: `cell0536.t7_32_62` germ at `u` towards `E₀`

On `b₃ > 1` the segment `[E₀, E₁] = [x₃ - x₂, x₆ - x₂]` is split at `u` by the plane `016`: `A2` owns `[u, E₁]`
(`φ₁ > 0`), `0536` owns `[E₀, u]` (`φ₁ < 0`; the other facet signs of the two cells agree).  The `0536` wall
`cell0536.t7_32_62` lists `-φ₁, φ₃, φ₄`: `-φ₁` vanishes at `u` and is positive at `E₀` (`φ₁(E₀) = (b₃ - 1) f₁(x₂)`),
`φ₃(u) > 0` is the branch hypothesis and `φ₄(u) > 0` is automatic.  So the 4-rim `[0, 6, 3, 5]` unimodal at `u`
certifies the wall. -/

/-- `CpDepthOK` (strict crown-free 4-cycle) gives a strict `rForm` certificate, via `rForm4_of_non_crown`
(`Type24CorePieces8`). -/
theorem rForm4_of_cpDepthOK {X : ZMod 4 → ℝ³} {w : ℝ³}
    (hdep : CpDepthOK ⟪X 0, w⟫ ⟪X 1, w⟫ ⟪X 2, w⟫ ⟪X 3, w⟫) :
    ∃ (i0 : ZMod 4) (L : ℕ), ∀ j : ZMod 4, 0 < ⟪rForm X i0 L j, w⟫ := by
  obtain ⟨h10, h21, h32, h03, c1, c2⟩ := hdep
  refine rForm4_of_non_crown X w (Ne.symm h10) (Ne.symm h21) (Ne.symm h32) (Ne.symm h03)
    (fun h => c2 ?_) (fun h => c1 ?_)
  · obtain ⟨h1, h3⟩ := max_le_iff.1 h
    obtain ⟨a, b⟩ := le_min_iff.1 h1
    obtain ⟨c, d⟩ := le_min_iff.1 h3
    exact ⟨lt_of_le_of_ne a h10, lt_of_le_of_ne b (Ne.symm h21), lt_of_le_of_ne d h32,
      lt_of_le_of_ne c (Ne.symm h03)⟩
  · obtain ⟨h0, h2⟩ := max_le_iff.1 h
    obtain ⟨a, b⟩ := le_min_iff.1 h0
    obtain ⟨c, d⟩ := le_min_iff.1 h2
    exact ⟨lt_of_le_of_ne a (Ne.symm h10), lt_of_le_of_ne c h21, lt_of_le_of_ne d (Ne.symm h32),
      lt_of_le_of_ne b h03⟩

/-- `φ₁(E₀) < 0` on `b₃ > 1`: `⟪-F.N 1, x₃ - x₂⟫ > 0`. -/
theorem neg_N1_E0_pos (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) : 0 < ⟪-F.N 1, x 3 - x 2⟫ := by
  have e3 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
  rw [inner_neg_left, ← F.hN 1 (x 3) (x 2), e3]
  have hf2' : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  nlinarith

/-- **FaceU-0536 (`cell0536.t7_32_62` germ at the `016` corner):** on `b₃ > 1`, `φ₃(u) > 0`, a crown-free strict
depth 4-cycle `(z₀, z₆, z₃, z₅)` at `u` (rim of `0536`) certifies the wall `cell0536.t7_32_62`. -/
theorem not_wallE_c0536t7_of_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (hdep : CpDepthOK ⟪x 0, a2u x⟫ ⟪x 6, a2u x⟫ ⟪x 3, a2u x⟫ ⟪x 5, a2u x⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hl0, hl1⟩ := lU_mem hb3
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have hc : 0 < oblX0 x 3 / oblX2 x 3 := div_pos ha3 (by linarith)
  have hp := a236Seg_lU F hb3
  have e : ∀ n : ℝ³, ⟪n, (1 - lU x) • (x 3 - x 2) + lU x • (x 6 - x 2)⟫ =
      oblX0 x 3 / oblX2 x 3 * ⟪n, a2u x⟫ := fun n => by
    rw [show (1 - lU x) • (x 3 - x 2) + lU x • (x 6 - x 2) = a236Seg x (lU x) from rfl, hp,
      real_inner_smul_right]
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cell0536.r i)) (w := a2u x) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  change 0 < ⟪_, (1 - lU x) • (x 3 - x 2) + lU x • (x 6 - x 2)⟫ ∨
    (⟪_, (1 - lU x) • (x 3 - x 2) + lU x • (x 6 - x 2)⟫ = 0 ∧ 0 < ⟪_, x 3 - x 2⟫)
  rw [e]
  rcases i with t | j
  · fin_cases t
    · right
      change oblX0 x 3 / oblX2 x 3 * ⟪-F.N 1, a2u x⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 2⟫
      rw [inner_neg_left, a2u_N1 F, neg_zero, mul_zero]
      exact ⟨rfl, neg_N1_E0_pos F hb3⟩
    · left; exact mul_pos hc hN3
    · left; exact mul_pos hc (a2u_N4 F hb3)
  · left; exact mul_pos hc (hr j)

/-- **FaceU-0536 at `E₀` (`cell0536.t7_32_62` germ at `E₀ = x₃ - x₂` towards `u`):** on `b₃ > 1`, `φ₄(E₀) ≥ 0` and a
crown-free strict depth 4-cycle `(z₀, z₆, z₃, z₅)` at `E₀` certify the wall (`-φ₁(E₀) > 0` from `b₃ > 1`,
`φ₃(E₀) > 0` automatic, `φ₄` rises to `E₁` when it vanishes at `E₀`). -/
theorem not_wallE_c0536t7_of_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    (hdep : CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cell0536.r i)) (w := x 3 - x 2) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_rise _ _ _ le_rfl one_pos fun i => ?_)
  change 0 < ⟪_, (1 - 0) • (x 3 - x 2) + (0 : ℝ) • (x 6 - x 2)⟫ ∨
    (⟪_, (1 - 0) • (x 3 - x 2) + (0 : ℝ) • (x 6 - x 2)⟫ = 0 ∧ 0 < ⟪_, x 6 - x 2⟫)
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rcases i with t | j
  · fin_cases t
    · exact Or.inl (neg_N1_E0_pos F hb3)
    · exact Or.inl (a236_N3_E0 F)
    · rcases hN4.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, a236_N4_E1 F⟩
  · exact Or.inl (hr j)

/-- **FaceU-0536 at the `0345` corner (`cell0536.t7_32_62` germ at `v₃` towards `E₀`):** for the branch
`b₃ > 1`, `φ₃(u) ≤ 0` (where the `A2` face is empty): `φ₃(E₁) < 0`, `φ₁(v₃) < 0`, `φ₄(v₃) > 0` and a crown-free
strict depth 4-cycle `(z₀, z₆, z₃, z₅)` at `v₃` certify the wall (`φ₃` vanishes at `v₃` and is positive at `E₀`).
`b₃ > 1` itself is not needed. -/
theorem not_wallE_c0536t7_of_v3 (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (hN1 : ⟪F.N 1, a2v3 x F⟫ < 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hdep : CpDepthOK ⟪x 0, a2v3 x F⟫ ⟪x 6, a2v3 x F⟫ ⟪x 3, a2v3 x F⟫ ⟪x 5, a2v3 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  obtain ⟨i0, L, hr⟩ := rForm4_of_cpDepthOK (X := fun i => x (cell0536.r i)) (w := a2v3 x F) hdep
  intro hW
  refine hW.1 i0 L (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  change 0 < ⟪_, a2v3 x F⟫ ∨ (⟪_, a2v3 x F⟫ = 0 ∧ 0 < ⟪_, x 3 - x 2⟫)
  rcases i with t | j
  · fin_cases t
    · left; change 0 < ⟪-F.N 1, a2v3 x F⟫; rw [inner_neg_left]; linarith
    · right; exact ⟨a2v3_N3 F h3, a236_N3_E0 F⟩
    · left; exact hN4
  · left; exact hr j

/-! ## The combined FaceU cover and the hole -/

/-- Projection of the `0536` wall `t7_32_62` from `AllWallE`. -/
theorem wallE_c0536t7_of_allWallE {F : S0xFac 9 s0x_S24 x} (h : AllWallE x F) :
    WallE_cell0536_t7_32_62 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The FaceU residue after the `0536` germ:** `FaceUHigh` and the `0536` rim `(z₀, z₆, z₃, z₅)` at `u` is not
strict crown-free (a tie of adjacent depths or a crown `{0, 3}` vs `{6, 5}`). -/
def FaceUCrown (x : Fin 7 → ℝ³) : Prop :=
  FaceUHigh x ∧ ¬ CpDepthOK ⟪x 0, a2u x⟫ ⟪x 6, a2u x⟫ ⟪x 3, a2u x⟫ ⟪x 5, a2u x⟫

/-- **FaceU cover:** on `b₃ > 1`, `φ₃(u) > 0`: `¬ A236E` (germs of `A2` at `u`), or `¬ WallE_cell0536_t7_32_62`
(germ of `0536` at `u`), or the crown residue `FaceUCrown`. -/
theorem faceU_cover (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F ∨ ¬ WallE_cell0536_t7_32_62 x F ∨ FaceUCrown x := by
  rcases faceU_germs F hb3 hN3 with h | h
  · exact Or.inl h
  · by_cases hd : CpDepthOK ⟪x 0, a2u x⟫ ⟪x 6, a2u x⟫ ⟪x 3, a2u x⟫ ⟪x 5, a2u x⟫
    · exact Or.inr (Or.inl (not_wallE_c0536t7_of_u F hb3 hN3 hd))
    · exact Or.inr (Or.inr ⟨h, hd⟩)

/-- **The crown residue after the germs at `E₀`:** `FaceUCrown`, and neither the `0536` germ at `E₀`
(`φ₄(E₀) ≥ 0`, crown-free `(z₀, z₆, z₃, z₅)` at `E₀`) nor the `Cp.t7` germ at `E₀` (`R4b`: `φ₂(E₀) < 0`,
`φ₄(E₀) > 0`, crown-free `(z₀, z₅, z₂, z₆)` at `E₀`) applies. -/
def FaceUCrownE0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  FaceUCrown x ∧
  ¬ (0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫) ∧
  ¬ (0 < ⟪-F.N 2, x 3 - x 2⟫ ∧ 0 < ⟪F.N 4, x 3 - x 2⟫ ∧
      CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫)

/-- **FaceU cover with the `E₀` germs:** on `b₃ > 1`, `φ₃(u) > 0`: `¬ A236E`, or `¬ WallE` of `0536.t7_32_62`
(germ at `u` or at `E₀`), or `¬ WallE` of the core wall `Cp.t7_32_36` (`R4b`), or the residue `FaceUCrownE0`. -/
theorem faceU_cover_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F ∨ ¬ WallE_cell0536_t7_32_62 x F ∨ ¬ WallE_cellCp_t7_32_36 x F ∨ FaceUCrownE0 x F := by
  rcases faceU_cover F hb3 hN3 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hE : 0 ≤ ⟪F.N 4, x 3 - x 2⟫ ∧
        CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫
    · exact Or.inr (Or.inl (not_wallE_c0536t7_of_E0 F hb3 hE.1 hE.2))
    · by_cases hR : 0 < ⟪-F.N 2, x 3 - x 2⟫ ∧ 0 < ⟪F.N 4, x 3 - x 2⟫ ∧
          CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫
      · exact Or.inr (Or.inr (Or.inl (not_wallE_Cp_t7_of_R4b_E0 F hb3 hR.1 hR.2.1 hR.2.2)))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hE, hR⟩))

/-- **FaceU with all walls empty:** `A236E` and `AllWallE` on the branch `b₃ > 1`, `φ₃(u) > 0` force the residue
`FaceUCrownE0` (generic in `(x, F)`, so it applies to the `π_24` twin as well). -/
theorem faceUCrownE0_of_allWallE (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (hA : A236E x F) (hW : AllWallE x F) (hCp : WallE_cellCp_t7_32_36 x F) : FaceUCrownE0 x F := by
  rcases faceU_cover_E0 F hb3 hN3 with h | h | h | h
  · exact absurd hA h
  · exact absurd (wallE_c0536t7_of_allWallE hW) h
  · exact absurd hCp h
  · exact h

/-- **FaceU on the hole:** a hole point (`OB1`) on the branch `b₃ > 1`, `φ₃(u) > 0` of `(x, F)` is in the
residue `FaceUCrownE0 x F`. -/
theorem holeLeaf_faceUCrownE0 {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫) : FaceUCrownE0 x F :=
  have hS := holeLeaf_allWallE2S hF
  faceUCrownE0_of_allWallE F hb3 hN3 (holeLeaf_a236E hF hO) ((allWallE2S_iff x F).1 hS).1.1
    (coreWallE_of_allWallE2S hS).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **FaceU on the hole, twin side:** the same on the `π_24` twin `(x ∘ π_24, sym24 F)`. -/
theorem holeLeaf_faceUCrownE0_twin {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hb3 : 1 < oblX2 (x ∘ Sym.pi24) 3) (hN3 : 0 < ⟪(Sym.sym24 F).N 3, a2u (x ∘ Sym.pi24)⟫) :
    FaceUCrownE0 (x ∘ Sym.pi24) (Sym.sym24 F) :=
  have hS := holeLeaf_allWallE2S hF
  faceUCrownE0_of_allWallE (Sym.sym24 F) hb3 hN3 (holeLeaf_a236E_twin hF hO) ((allWallE2S_iff x F).1 hS).2.1
    (coreWallE_of_allWallE2S hS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Minimality.T24.Cell
