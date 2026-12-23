module

public import MathlibSubset
public import Minimality.K02General
public import Minimality.TailALFlip

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

set_option linter.unusedSimpArgs false

namespace Minimality.RowC01234N

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.TailFlipFacet Minimality.TailALFlip

noncomputable def Lam2_244 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  aD Y 1 * dD Y 0 + aD Y 2 * (dD Y 1 - dD Y 0)

macro "dt2" : tactic =>
  `(tactic| (simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring))

section tab
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

private theorem h3_of (H : Facts Y s t) :
    Y 3 = s • (Y 4 - ![1, 0, 0]) + t • (Y 5 - ![1, 0, 0]) + ![1, 0, 0] := by
  rw [← H.hY0]; exact eq_add_of_sub_eq H.hx3

/-- convSet closure for `σ = x0 - x1` on the cycle 0,1,2,3,4. -/
theorem sigmaA_mem_closure_convSet (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y))
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) :
    (Y 0 - Y 1) ∈ closure (convSet (y01234 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y01234_inj H) y01234_mem hq₀) fun i => ?_
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have h1 : y01234 Y (0 + 1) = Y 1 := rfl
    have h2 : y01234 Y (0 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 1]).det = 0 := by dt H
    rw [h]
  · have h1 : y01234 Y (1 + 1) = Y 2 := rfl
    have h2 : y01234 Y (1 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 1]).det = Y 3 2 := by dt H
    rw [h]; exact H.p32.le
  · have h1 : y01234 Y (2 + 1) = Y 3 := rfl
    have h2 : y01234 Y (2 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 1]).det =
        (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1) := by dt H
    rw [h]; exact hN
  · have h1 : y01234 Y (3 + 1) = Y 4 := rfl
    have h2 : y01234 Y (3 + 2) = Y 0 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 1]).det = t * aD Y 1 := by
      unfold aD; rw [h3_of H]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact (mul_pos H.ht H.a1).le
  · have h1 : y01234 Y (4 + 1) = Y 0 := rfl
    have h2 : y01234 Y (4 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 0 - Y 1]).det = 0 := by dt H
    rw [h]

/-! ### Satisfiability: exact point with g = 0 (seam), all hypotheses of both rows. -/

end tab
end Minimality.RowC01234N
