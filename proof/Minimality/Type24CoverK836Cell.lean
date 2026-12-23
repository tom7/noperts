module

public import Minimality.CornerEQCert
public import Minimality.Type24CoverOB1

/-!
# Type24CoverK836Cell

First shape-cell theorem (a semialgebraic set of shapes) in circuit form around `k00836`
(`OB1-K836-CELL-SPEC.md`).

Replaces the single-shape hypothesis `frameY x 1 0 2 6 = Yd` of `k836_rupert` by `K836Cell Y`,
a conjunction of:
- pivot-leaf validity literals for the 5 symbolic triples (`436`, `574`, `591`, `741`, `904`),
- instance facet/det sign literals (`IF5`, `IF7`, `IF8`, `IR0`, `IR1`, `IR3`, `IR4`), and
- circuit-minor sign literals (`α_i ≥ 0`, `β_c ≥ 0`, and positive diagonal) for choices `e1`, `e2`, `e3`
  (with `e0` handled directly by `symOuter u u` and `u₀ ≠ 0` from `IF5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option linter.dupNamespace false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1 Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT

namespace Minimality.CoverOB1.K836Cell

/-! ### Generic lemmas L1 (facet sign from frame dets) and L2 (circuit DualOK) -/

section L1

private theorem det_linear_cramer (l0 l1 l2 : ℝ) (v1 v2 vw vab : Fin 3 → ℝ)
    (h1 : l0 * v1 0 + l1 * v1 1 + l2 * v1 2 = 0)
    (h2 : l0 * v2 0 + l1 * v2 1 + l2 * v2 2 = 0) :
    (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det =
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det := by
  have hid :
      (l0 * vab 0 + l1 * vab 1 + l2 * vab 2) * (Matrix.of ![v1, v2, vw]).det -
      (l0 * vw 0 + l1 * vw 1 + l2 * vw 2) * (Matrix.of ![v1, v2, vab]).det =
      (l0 * v1 0 + l1 * v1 1 + l2 * v1 2) * (Matrix.of ![v2, vw, vab]).det -
      (l0 * v2 0 + l1 * v2 1 + l2 * v2 2) * (Matrix.of ![v1, vw, vab]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, h2, zero_mul, zero_mul, sub_self] at hid
  linarith

/-- **L1 (facet sign from frame determinants):** for `F : S0xFac 9 s0x_S24 x`, a facet `t`
containing `j1, j2, j3` and missing `w`, and any `a, b`:
`⟪F.N t, x a - x b⟫ * det(Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1) =
  F.f t (x w) * det(Y j2 - Y j1, Y j3 - Y j1, Y a - Y b)`. -/
theorem facet_inner_det_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det =
      F.f t (x w) * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det := by
  let E := frameE x 1 0 2 6
  have hsub : ∀ i j : Fin 7, x i - x j = emb E (Y i - Y j) := fun i j => by
    rw [← hY i, ← hY j, frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
    simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
    abel
  let L : (Fin 3 → ℝ) → ℝ := fun u => ⟪F.N t, emb E u⟫
  let l0 := L (Pi.single 0 1)
  let l1 := L (Pi.single 1 1)
  let l2 := L (Pi.single 2 1)
  have hL : ∀ u : Fin 3 → ℝ, L u = l0 * u 0 + l1 * u 1 + l2 * u 2 := by
    intro u
    have hu : u = u 0 • Pi.single 0 (1 : ℝ) + u 1 • Pi.single 1 (1 : ℝ) +
        u 2 • Pi.single 2 (1 : ℝ) := by
      ext c; fin_cases c <;> simp
    have hemb : ∀ (r : ℝ) (v : Fin 3 → ℝ), emb E (r • v) = r • emb E v := fun r v => by
      simp [emb, Matrix.mulVec_smul]
    have hemb_add : ∀ v1 v2 : Fin 3 → ℝ, emb E (v1 + v2) = emb E v1 + emb E v2 := fun v1 v2 => by
      simp [emb, Matrix.mulVec_add]
    conv_lhs => rw [hu]
    simp only [L, hemb_add, hemb, inner_add_right, inner_smul_right, l0, l1, l2]
    ring
  have hL_diff : ∀ i j : Fin 7, ⟪F.N t, x i - x j⟫ = L (Y i - Y j) := fun i j => by
    simp only [L, ← hsub i j]
  have hf1 : F.f t (x j1) = 0 := F.zero t j1 hj1
  have hf2 : F.f t (x j2) = 0 := F.zero t j2 hj2
  have hf3 : F.f t (x j3) = 0 := F.zero t j3 hj3
  have h1 : l0 * (Y j2 - Y j1) 0 + l1 * (Y j2 - Y j1) 1 + l2 * (Y j2 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, F.inner_sub, hf2, hf1, sub_self]
  have h2 : l0 * (Y j3 - Y j1) 0 + l1 * (Y j3 - Y j1) 1 + l2 * (Y j3 - Y j1) 2 = 0 := by
    rw [← hL, ← hL_diff, F.inner_sub, hf3, hf1, sub_self]
  have hcr := det_linear_cramer l0 l1 l2 (Y j2 - Y j1) (Y j3 - Y j1) (Y w - Y j1) (Y a - Y b) h1 h2
  rw [← hL, ← hL, ← hL_diff, ← hL_diff, F.inner_sub t w j1, hf1, sub_zero] at hcr
  exact hcr

end L1

section L2

end L2

/-! ### Frame helpers for general `Y` -/

section FrameY

end FrameY

/-! ### Symbolic pivot rows, instance rows, and `K836Cell` -/

/-! ### Symmetry helpers for `pivC` and `symOuter` -/

/-! ### Main cell theorem -/

/-! ### Satisfiability at the centre `Yd` -/

section Sat

end Sat

end Minimality.CoverOB1.K836Cell
