module

public import Compact.Quaternion
public import Compact.Leaf
public import MinimalityExtra.NearMiddle

@[expose] public section

/-!
# Regions near the identity, by the certificates of `MinimalityExtra`

`NearCover.lean` and `NearPack.lean` in `MinimalityExtra` have certificates that a rotation in a small ball around the identity gives no fit, also with contact, for the views of a
cone. Here is what they say about the poses of this library.
-/

namespace Compact

open scoped Matrix
open Noperts MinimalityExtra.NearCover

/-- The Cayley matrix of `u` is the rotation with the quaternion `(1, u)`. -/
theorem cayleyMatrix_mulVec (u x : Fin 3 → ℝ) : qsq 1 u • (cayleyMatrix (u 0) (u 1) (u 2) *ᵥ x) = turn 1 u x := by
  have h := cayleyDenom_ne (u 0) (u 1) (u 2)
  have e : qsq 1 u = cayleyDenom (u 0) (u 1) (u 2) := by simp [qsq, cayleyDenom, dotProduct, Fin.sum_univ_three]; ring
  rw [e, ← turnMat_mulVec]
  funext i
  fin_cases i <;> simp [cayleyMatrix, turnMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp

/-- **A pose with a small rotation is good**, if its view has a certificate. -/
theorem good_of_noFit {P : Solid} {D : Dat} {sides : List (V3 × V3 × V3)} (hrows : rowsMidOk D.R D.tab P.pts sides = true) {n u : Fin 3 → ℝ}
    (h : NoFit D (n 0, n 1, n 2)) (hu : (D.R : ℝ) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ≤ 1) : Good P.vert n 1 u := by
  intro hp
  obtain ⟨τ, hτ⟩ := hp
  have hv : Scaled (fun i => WithLp.toLp 2 (P.vert i)) 1 P.pts := by
    refine ⟨one_pos, rfl, fun i => ?_⟩
    rw [← List.getElem_eq_getD (h := i.2)]
    simp [Solid.vert, vec]
  have hs : 0 < qsq 1 u := by
    have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [qsq]; linarith
  have hfit : FitShift (fun i => WithLp.toLp 2 (P.vert i)) (cayleyMatrix (u 0) (u 1) (u 2)) n ((qsq 1 u)⁻¹ • τ) := by
    intro m hm i b hb
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hb i
    obtain ⟨j, hj⟩ := hτ m hm hm0 i
    refine le_of_mul_le_mul_left ?_ hs
    rw [← cayleyMatrix_mulVec, dotProduct_smul, smul_eq_mul] at hj
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hs.ne']
    exact hj.le.trans (mul_le_mul_of_nonneg_left (hb j) hs.le)
  obtain ⟨h0, h1, h2⟩ := cayley_eq_zero_of_fitShift one_pos h hu (rows_of_fitShift hv hrows hu hfit)
  have : u = 0 := by funext i; fin_cases i <;> assumption
  subst this
  exact good_identity n 1 ⟨τ, hτ⟩

end Compact

end
