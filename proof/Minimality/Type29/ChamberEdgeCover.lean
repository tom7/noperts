module

public import Minimality.Type29.ChamberTie

@[expose] public section

/-! The strict crossing of the common quartet rules out a vertical 2−1 edge. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Away from the coplanar quartet wall, the weak transverse signs
of edge 2−1 force one sign to be strict. -/
theorem chamberEdge21Strict_of_noncoplanar (N : NF29 x)
    (hcross : N.s * N.b2 ≠ N.t * N.a2) (h21 : ChamberEdge21Signs N) : ChamberEdge21Strict N := by
  refine ⟨h21, ?_⟩
  by_contra h
  push Not at h
  have h4 := le_antisymm h21.1 h.1
  have h5 := le_antisymm h21.2 h.2
  have he : N.t * (P2_sp N.a2 N.b2 N.h2 N.s N.t - N.s) -
      N.s * (D234_sp N.a2 N.b2 N.h2 N.s N.t - N.t) =
      S_sp N.s N.t * (N.t * N.a2 - N.s * N.b2) := by
    unfold P2_sp D234_sp S_sp
    ring
  rw [h4, ← h5, sub_self, sub_self, mul_zero, mul_zero, sub_self] at he
  exact hcross (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (sub_pos.mpr N.hst).ne')).symm

/-- The 2−1 row can force vertex 1 below vertex 4 despite having adverse
transverse signs. The comparison is independent of the Gram entries. -/
def ChamberLowEdge21 (N : NF29 x) : Prop :=
  let A := P2_sp N.a2 N.b2 N.h2 N.s N.t - N.s
  let B := D234_sp N.a2 N.b2 N.h2 N.s N.t - N.t
  0 < B ∧ N.t * A < (1 - N.t) * B

/-- When the 2−1 row fails, the shape comparison forces the order
2 ≤ 1 < 4 < 6 ≤ 3 along the mixed ray. -/
theorem lexAny_of_chamberLowEdge21 (N : NF29 x) (hOB : OB6 x) (hq : ChamberQOtherCell N)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 ≤ chamberQAxis5 N)
    (hshape : ChamberLowEdge21 N) (h36 : 0 ≤ ⟪chamberQView N, x 3 - x 6⟫)
    (h21 : ⟪chamberQView N, x 2 - x 1⟫ ≤ 0) : LexAny29 (s0x_fac29 N.facets) := by
  let q := chamberQView N
  let A := P2_sp N.a2 N.b2 N.h2 N.s N.t - N.s
  let B := D234_sp N.a2 N.b2 N.h2 N.s N.t - N.t
  obtain ⟨hB, hratio⟩ : 0 < B ∧ N.t * A < (1 - N.t) * B := hshape
  have ha := chamberQ_depth4_neg_of_mixed N hOB h4 h5
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  have hrow : A * ⟪q, x 4 - x 6⟫ + B * ⟪q, x 5 - x 6⟫ ≤ 0 := by
    have hd := congrArg (fun z : ℝ³ => ⟪q, z⟫) (chamber_edge21_scaled N)
    simp only [inner_add_right, real_inner_smul_right] at hd
    change S_sp N.s N.t * ⟪q, x 2 - x 1⟫ =
      A * ⟪q, x 4 - x 6⟫ + B * ⟪q, x 5 - x 6⟫ +
        (S_sp N.s N.t * N.h2) * ⟪q, x 3 - x 6⟫ at hd
    linarith only [hd, mul_nonpos_of_nonneg_of_nonpos hS.le h21,
      mul_nonneg (mul_nonneg hS.le N.hh2.le) h36]
  have h14vec : S_sp N.s N.t • (x 1 - x 4) =
      (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) := by
    calc
      _ = S_sp N.s N.t • (x 1 - x 6) - S_sp N.s N.t • (x 4 - x 6) := by module
      _ = _ := by rw [(nf29_q_coords N).2.1]; dsimp [S_sp]; module
  have h14 := congrArg (fun z : ℝ³ => ⟪q, z⟫) h14vec
  simp only [inner_add_right, real_inner_smul_right] at h14
  have hp : B * (S_sp N.s N.t * ⟪q, x 1 - x 4⟫) < 0 := by
    rw [h14]
    calc
      _ = ((1 - N.t) * B - N.t * A) * ⟪q, x 4 - x 6⟫ +
          N.t * (A * ⟪q, x 4 - x 6⟫ + B * ⟪q, x 5 - x 6⟫) := by ring
      _ < 0 := add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hratio) ha)
        (mul_nonpos_of_nonneg_of_nonpos N.ht.le hrow)
  exact lexAny_of_chamberQOther_low21 N hq h21
    (neg_of_mul_neg_right (neg_of_mul_neg_right hp hB.le) hS.le) ha h36

end Minimality.H29
