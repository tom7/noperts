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

/-- **Collar i = 1 is empty on type 24 shapes.**  Rows in the tree's `pairG` form (`rowL1_note`, `rowL2_note`, `pivC`):
FA, FD fail (`pairG .. <= 0`), L1 note 1 fails, L2 notes 1, 2 hold.  `hC4` (`c4 >= 1`) and `hNr` (`R > 0`) are hypotheses. -/
theorem collar_i1_empty_T {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hC4 : 1 ≤ frameY x 1 0 2 6 4 2)
    (hNr : 0 < frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 2 - frameY x 1 0 2 6 4 0 * frameY x 1 0 2 6 3 2
        + frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 4 2 - frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 3 2
        + frameY x 1 0 2 6 3 2 - frameY x 1 0 2 6 4 2)
    (hFA : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFA (frameY x 1 0 2 6)) (sigFA (frameY x 1 0 2 6))) ≤ 0)
    (hFD : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFD (frameY x 1 0 2 6)) (sigFD (frameY x 1 0 2 6))) ≤ 0)
    (hL11 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 1 0) ≤ 0)
    (hL21 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 1 0))
    (hL23 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 2 0)) : False := by
  have hE := frameE_det_ne_of_fac F
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  -- shape facts, in terms of Y
  have hd4 := d236_pos F 4 (by decide)
  have hd0 := d236_pos F 0 (by decide)
  have hgg := g1_det_nonneg F hg1
  simp only at hd4 hd0 hgg
  have hside := Minimality.T24.OSpec.b1tx2_side026 F
  have hdet : ∀ a b c d e f : Fin 7, vol3 (x a - x b) (x c - x d) (x e - x f) =
      (frameE x 1 0 2 6).det *
        (Matrix.of ![frameY x 1 0 2 6 a - frameY x 1 0 2 6 b, frameY x 1 0 2 6 c - frameY x 1 0 2 6 d,
          frameY x 1 0 2 6 e - frameY x 1 0 2 6 f]).det := by
    intro a b c d e f
    have : vol3 (x a - x b) (x c - x d) (x e - x f) = det3 (x a - x b) (x c - x d) (x e - x f) := by
      simp only [vol3, det3_expand]; ring
    rw [this]
    exact det3_of hE (frameY x 1 0 2 6) (fun _ => rfl) a b c d e f
  have hs1 := hdet 2 0 6 0 1 0
  have hs4 := hdet 2 0 6 0 4 0
  have hB3 := b3_gt_one F hC hg1
  have hB3' : 1 < frameY x 1 0 2 6 3 1 := by
    have heq := frameY_eq_obl hE 3
    have hc := congrArg (fun v => v 1) heq
    simpa using hc.symm ▸ hB3
  have hpp0 : frameY x 1 0 2 6 3 ≠ frameY x 1 0 2 6 2 := by
    intro h
    have h1 := frame_eq x 1 0 2 6 hE 3
    have h2 := frame_eq x 1 0 2 6 hE 2
    rw [h] at h1
    exact absurd ((Minimality.EdgeViewLink.inj_of_fac24 F) (h1.trans h2.symm)) (by decide)
  have eL11 : rowL1_note x 1 0 2 6 1 0 =
      symOuter (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := rfl
  have eL21 : rowL2_note x 1 0 2 6 1 0 =
      symOuter (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 4) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) := rfl
  have eL23 : rowL2_note x 1 0 2 6 2 0 =
      symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) := rfl
  rw [eL11, pairG_symOuter_eq _ hsy] at hL11
  rw [eL21, pairG_symOuter_eq _ hsy] at hL21
  rw [eL23, pairG_symOuter_eq _ hsy] at hL23
  rw [pairG_pivC_eq _ hsy] at hFA hFD
  have hquad : ∀ w : Fin 3 → ℝ, 0 ≤ ipG (frameGram x 1 0 2 6) w w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [ipG]
    · exact (frameGram_quad x 1 0 2 6 hE w hw).le
  have hppY : 0 < ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
      (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) :=
    frameGram_quad x 1 0 2 6 hE _ (sub_ne_zero.mpr hpp0)
  obtain ⟨a3, b3, c3, a4, b4, c4, hY⟩ := collar_bridge F ht hx3
  have hE2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  rw [hs1, hs4] at hside
  rw [hY] at hd4 hd0 hgg hside hC4 hNr hFA hFD hL11 hL21 hL23 hppY hB3'
  have hq4 := hquad (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2)
  rw [hY] at hq4
  generalize (frameE x 1 0 2 6).det = dE at hside hE2
  simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply] at hd4 hd0 hgg hside hC4 hNr hB3'
  have hNp : 0 < a4 + b4 + c4 - 1 := by
    have key : 0 < dE ^ 2 * (a4 + b4 + c4 - 1) := by nlinarith [hside]
    exact (mul_pos_iff_of_pos_left hE2).mp key
  have hv : ∀ u v : Fin 3 → ℝ, ∀ u' v' : Fin 3 → ℝ, u = u' → v = v' →
      ipG (frameGram x 1 0 2 6) u v = ipG (frameGram x 1 0 2 6) u' v' := by
    intro u v u' v' h1 h2; rw [h1, h2]
  refine collar_i1_empty (frameGram x 1 0 2 6) hsy a3 b3 c3 a4 b4 c4 s t hs ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold Dfr; linarith) hNp (by linarith) (by linarith) (by linarith) (by linarith) hC4
  · convert hppY using 2 <;> (ext k; fin_cases k <;> simp [collarPt])
  · convert hq4 using 2 <;> (ext k; fin_cases k <;> simp [collarPt])
  · linarith
  · linarith
  · convert hL11 using 2 <;> (ext k; fin_cases k <;> simp [collarPt])
  · convert hL21 using 2 <;> (ext k; fin_cases k <;> first | (simp [collarPt]; done) | (simp [collarPt]; linarith))
  · convert hL23 using 2 <;> (ext k; fin_cases k <;> first | (simp [collarPt]; done) | (simp [collarPt]; linarith))

end Minimality.T24.CollarI1T
