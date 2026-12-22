/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarI1
public import Minimality.Type24TailHinge
public import Minimality.Type24OffOB1B1TClassA

@[expose] public section

/-!
# Collar i = 1 on a type 24 shape (`collar_i1_empty_T`)

Bridge from `Type24CollarI1` (explicit frame points `collarPt`) to a shape `x` with `F : S0xFac 9 s0x_S24 x`,
`CbarIn x`: `frameY x 1 0 2 6 = collarPt ..` (`collar_bridge`), shape facts `hD, hNp, hNq, hg1` from
`d236_pos`, `b1tx2_side026`, `g1_det_nonneg`, and the rows in the tree's `pairG` form.
`R > 0` (`hNr`) and `c4 >= 1` (`hC4`) stay hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.CollarI1T

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1

theorem pairG_pivC_eq (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a) (ρ σ : Fin 3 → ℝ) :
    pairG G (pivC ρ σ) = - ipG G ρ σ := by
  simp only [pairG, pivC, ipG, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]; ring

theorem pairG_symOuter_eq (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a) (u w : Fin 3 → ℝ) :
    pairG G (symOuter u w) = ipG G u w := by
  rw [pairG_symOuter G hs]
  simp only [pairG, outerM, ipG]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- frame coordinates of a shape with the Lemma M decomposition are `collarPt`. -/
theorem collar_bridge {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ a3 b3 c3 a4 b4 c4 : ℝ,
      frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t := by
  have hE := frameE_det_ne_of_fac F
  have h3 := frameY_hx3 hx3
  simp only at h3
  refine ⟨frameY x 1 0 2 6 3 0, frameY x 1 0 2 6 3 1, frameY x 1 0 2 6 3 2,
    frameY x 1 0 2 6 4 0, frameY x 1 0 2 6 4 1, frameY x 1 0 2 6 4 2, ?_⟩
  have h5 : frameY x 1 0 2 6 5 = collarPt (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1)
      (frameY x 1 0 2 6 3 2) (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2) s t 5 := by
    ext k
    have hk := congrFun h3 k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    have h0 := frameY_0 hE
    have : (frameY x 1 0 2 6 5 k) = (frameY x 1 0 2 6 0 k) +
        ((frameY x 1 0 2 6 3 k - frameY x 1 0 2 6 0 k)
          - s * (frameY x 1 0 2 6 4 k - frameY x 1 0 2 6 0 k)) / t := by
      field_simp; linarith
    rw [this, h0]; fin_cases k <;> simp [collarPt]
  funext i
  fin_cases i
  · simp [collarPt, frameY_0 hE]
  · simp [collarPt, frameY_1]
  · simp [collarPt, frameY_2 hE]
  · ext k; fin_cases k <;> simp [collarPt]
  · ext k; fin_cases k <;> simp [collarPt]
  · exact h5
  · simp [collarPt, frameY_6 hE]

end Minimality.T24.CollarI1T
