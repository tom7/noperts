module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top
public import Minimality.FaceChordFac
public import Minimality.Type24NxSign

/-!
# Type 24: the cone `J_54 = cone(U_5, U_4)` of facet `0345` in the hidden-cap cone

Formalizes `regionJ_left`, `regionJ_right`, `regionJ_mid`, `regionJ`, and `isRupert_J54_rob5`
in `Minimality.T24.EJ`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EJ

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC Minimality.FaceChord

variable {x : Fin 7 → ℝ³}

/-! ## Cells and cycles -/

/-- Rim cycle `0 4 6 2 5`. -/
def cP : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

/-- Rim cycle `2 5 3 4 6`. -/
def cM : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

/-! ## The shape-only ends -/

/-- `σ` of `X_3 - X_0 = σ (X_4 - X_0) + τ (X_5 - X_0)` (Cramer in the `(b, c)` coordinates). -/
noncomputable def sigJ (x : Fin 7 → ℝ³) : ℝ :=
  (oblX2 x 3 * oblX6 x 5 - oblX6 x 3 * oblX2 x 5) / (oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)

/-- The `c_a`-coordinate of `V_L`. -/
noncomputable def caL (x : Fin 7 → ℝ³) : ℝ := if sigJ x ≤ 1 then oblX0 x 5 - 1 else oblX0 x 3 - oblX0 x 4

/-! ## Private Lemma-M & coordinate helpers -/

/-! ## (i) Region lemmas -/

/-! ## (i) assembled (proved from the region lemmas) -/

theorem n3_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]
  have := F.neg 3 2 (by decide)
  linarith

/-! ## (ii) The leaves -/

private theorem det3_expand' (a b c : ℝ³) :
    det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp only [det3, inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

private theorem cross_cross_eq (a b c : ℝ³) :
    cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner3]
  fin_cases i <;> simp <;> ring

private theorem det3_perp_ne {N3 Nt a c : ℝ³} (hN3 : N3 ≠ 0) (ha : a ≠ 0)
    (h3a : ⟪N3, a⟫ = 0) (h3c : ⟪N3, c⟫ = 0) (hta : ⟪Nt, a⟫ = 0) (htc : ⟪Nt, c⟫ ≠ 0) :
    det3 a c N3 ≠ 0 := by
  intro h0
  have hN3_2 : ⟪N3, N3⟫ ≠ 0 := (real_inner_self_pos.mpr hN3).ne'
  have ha_2 : ⟪a, a⟫ ≠ 0 := (real_inner_self_pos.mpr ha).ne'
  have hcross : cross a c = 0 := by
    have hid : ⟪N3, N3⟫ • cross a c =
        det3 a c N3 • N3 + ⟪N3, a⟫ • cross N3 c - ⟪N3, c⟫ • cross N3 a := by
      ext i
      simp only [det3_expand', PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, inner3]
      fin_cases i <;> simp <;> ring
    rw [h0, h3a, h3c, zero_smul, zero_smul, zero_smul, add_zero, sub_zero] at hid
    exact (smul_eq_zero.mp hid).resolve_left hN3_2
  have hcol : ⟪a, a⟫ • c = ⟪a, c⟫ • a := by
    have hid : ⟪a, a⟫ • c - ⟪a, c⟫ • a = -cross a (cross a c) := by
      rw [cross_cross_eq]; module
    have hcz : cross a (0 : ℝ³) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hcross, hcz, neg_zero] at hid
    exact sub_eq_zero.mp hid
  have hnt := congrArg (fun w => ⟪Nt, w⟫) hcol
  simp only [real_inner_smul_right, hta, mul_zero] at hnt
  exact htc ((mul_eq_zero.mp hnt).resolve_left ha_2)

end Minimality.T24.EJ
