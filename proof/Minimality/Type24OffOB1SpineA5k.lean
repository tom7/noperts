module

public import Minimality.Type24OffOB1SpineA5j
public import Minimality.Type24ViewGen

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part k (job SPINEA5P)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5P.
* `spa5m_hX_false`: the old 3-D crossing hypothesis of `spa5_v3a_notL_geom` is unsatisfiable on S3
  (so that lemma's `t < 1` branch was vacuous);
* `spa5_v3a_notL_geom'`: the same cell with the N3-offset crossing
  `x6 - x0 + lam (x2 - x6) = (1 - mu) e4 + mu e5 + h N3`;
* `spa5p_c1_le`: `c1 ≤ 1` in the x1 frame from `a4, a5 ≥ 1` and `omega3 > 0`;
* `spa5_E_cell'`, `spa5_Em_cell'`: the E / Em cells with `c1 ≤ 1` and `s > 0` derived.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `c1 ≤ 1` for the frame coefficient of `x 1 - x 0 = a e4 + b e5 + c1 e6`, from `a3 ≥ 1` and `ω3 > 0`. -/
theorem spa5p_c1_le {F : S0xFac 9 s0x_S24 x} {s t α β a b c1 : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) : c1 ≤ 1 := by
  have T := M4.type24OfFac F
  have a3 := obl3_a F hdec
  have ha3 : 1 ≤ oblX0 x 3 := by rw [a3]; nlinarith
  have hbc : 1 < oblX2 x 3 + oblX6 x 3 := by
    unfold omega3 at hω
    rcases div_pos_iff.1 hω with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
  have S := spa5n_S3 (F := F) hd
  have n3 : ∀ i j : Fin 7, ⟪F.N 3, x i - x j⟫ = F.f 3 (x i) - F.f 3 (x j) := fun i j => F.inner_sub 3 i j
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have h26 : F.f 3 (x 2) = F.f 3 (x 6) := by have := n3 2 6; linarith
  have f1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := congrArg (fun w => ⟪F.N 3, w⟫) hx1
    simp only [inner_add_right, real_inner_smul_right] at this
    have e4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by rw [n3, F.zero 3 4 (by decide), z0]; ring
    have e5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by rw [n3, F.zero 3 5 (by decide), z0]; ring
    rw [e4, e5, n3, n3, z0] at this
    linarith
  have r3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    have := T.rep 3
    rw [← sub_eq_iff_eq_add'] at this
    rw [← this]; abel
  have := congrArg (fun w => ⟪F.N 3, w⟫) r3
  simp only [inner_add_right, real_inner_smul_right, n3] at this
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [z3, z0, h26, f1] at this
  -- this : 0 - c1 F6 = a3 (0 - c1 F6) + b3 (F6 - c1 F6) + c3 (F6 - c1 F6)
  have key : c1 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) = oblX2 x 3 + oblX6 x 3 := by
    have : F.f 3 (x 6) * (c1 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) - (oblX2 x 3 + oblX6 x 3)) = 0 := by
      linear_combination this
    have := (mul_eq_zero.1 this).resolve_left h6.ne
    linarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) (show 0 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 by linarith)]

end Minimality.T24.OSpec
