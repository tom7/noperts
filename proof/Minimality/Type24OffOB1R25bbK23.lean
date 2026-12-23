module

public import Minimality.Type24OffOB1R25bbB57

/-!
# Type 24 off-`OB1`, R25bb corner, `Q < 0`: the edge view `K23` along `23` (job R25BB-K23-LEAN)

nopert229 notes/R25BBL-SPEC.md, sections 13.2-13.3.  At `u = (x2 - x3) + eps • (x6 - x3)` (on the circle of facet `236`)
the facet signs, depths and rim are exactly those of the `A7` cell (`R25bbLetAt_A7`, rim `0 6 2 5`), all derived from the
R25bb literals, `Q < 0`, `D1(6) = ⟪x6 - x4, x2 - x5⟫ - P > 0` (`hK`) and the injectivity letter `hinj`.  Named hypotheses:
`hN1` (facet `016` not turned away at level 1; its negation is the rim `0 1 6 2 5` case, not covered here) and `hoff`
(generic position of the view, fails on a codimension-1 set).
* `r25bbl_K23_anchor`, `r25bbl_K23_fcv` (`FaceChordView F 7` via `r25bbl_fcv_A7_at`).
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec
open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- The K23 view: along the edge `x2 - x3` of facet 236, tilted towards `x6 - x3`. -/
noncomputable def r25bbl_uK23 (x : Fin 7 → ℝ³) (eps : ℝ) : ℝ³ := (x 2 - x 3) + eps • (x 6 - x 3)

set_option maxHeartbeats 3200000 in
/-- **K23 anchor** (R25bb, `Q < 0`): for small `eps > 0` the A7 letters hold at the K23 view
`(x2 - x3) + eps (x6 - x3)` (rim 0 5 2 6, chord 2-6, far vertex 0).  Named: `hK` (`D1(6) > 0`), `hinj`
(`D1(6) ≠ D1(2)`), `hN1` (016 not turned away at level 1; else rim 0 1 6 2 5), `hoff`. -/
theorem r25bbl_K23_anchor (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hK : ⟪x 5 - x 4, x 5 - x 3⟫ < ⟪x 6 - x 4, x 2 - x 5⟫)
    (hinj : ⟪x 6 - x 4, x 2 - x 5⟫ - ⟪x 2 - x 5, x 2 - x 5⟫ ≠ ⟪x 5 - x 4, x 5 - x 3⟫)
    (hN1 : 0 ≤ ⟪F.N 1, x 2 - x 3⟫)
    (hoff : r25bbl_hoff F 7 6 2 0) :
    ∃ eps : ℝ, 0 < eps ∧ ⟪F.N 7, r25bbl_uK23 x eps⟫ = 0 ∧ R25bbLetAt_A7 F (r25bbl_uK23 x eps) := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ, e25, hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2, hA, hB⟩ :=
    r25bbl_base F h4 h5 hra hb he hr5
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg (neg_nonneg.mpr hc) (show (0:ℝ) ≤ s + t - 1 by linarith)]
  have hs1 : s < 1 := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg (sub_nonneg.mpr hc) hA.le, mul_pos ht hC]
  have ht1 : t < 1 := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_pos hs hC]
  -- orthogonality atoms
  have v53 : ⟪x 6 - x 4, x 5 - x 3⟫ = 0 := by
    rw [show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_right, real_inner_comm, v2, neg_zero]
  have zp : ⟪x 2 - x 5, x 5 - x 3⟫ = 0 := by rw [e25, real_inner_smul_left, v53, mul_zero]
  have z0 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by rw [e25, real_inner_smul_left, h5, mul_zero]
  have z0' : ⟪x 5 - x 0, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact z0
  have g5 : ⟪x 5 - x 0, x 5 - x 3⟫ = 0 := by
    rw [show x 5 - x 0 = -(x 0 - x 5) by abel, show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_neg]
    exact hr5
  have he2 : ⟪x 4 - x 0, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact he
  have P1 : ⟪x 4 - x 0, x 5 - x 3⟫ = -⟪x 5 - x 4, x 5 - x 3⟫ := by
    rw [show x 4 - x 0 = -(x 5 - x 4) + (x 5 - x 0) by abel, inner_add_left, inner_neg_left, g5, add_zero]
  have L1 : ⟪x 2 - x 0, x 2 - x 3⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel,
      show x 2 - x 3 = (x 2 - x 5) + (x 5 - x 3) by abel]
    simp only [inner_add_left, inner_add_right, zp, z0', g5]; ring
  have L2 : ⟪x 6 - x 0, x 2 - x 3⟫ = ⟪x 6 - x 4, x 2 - x 5⟫ - ⟪x 5 - x 4, x 5 - x 3⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) by abel,
      show x 2 - x 3 = (x 2 - x 5) + (x 5 - x 3) by abel]
    simp only [inner_add_left, inner_add_right, v53, he2, P1]; ring
  have L3 : ⟪x 2 - x 3, x 5 - x 3⟫ = ⟪x 5 - x 3, x 5 - x 3⟫ := by
    rw [show x 2 - x 3 = (x 2 - x 5) + (x 5 - x 3) by abel, inner_add_left, zp, zero_add]
  have R0 : ⟪x 0 - x 5, x 2 - x 3⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, show x 2 - x 3 = (x 2 - x 5) + (x 5 - x 3) by abel,
      inner_neg_left, inner_add_right, z0', g5]; ring
  have R1 : ⟪x 0 - x 5, x 6 - x 3⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have h5c : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel,
      show x 6 - x 3 = (x 6 - x 4) + ((x 4 - x 0) - (x 5 - x 0)) + (x 5 - x 3) by abel,
      inner_neg_left]
    rw [inner_add_right, inner_add_right, inner_sub_right (x 5 - x 0) (x 4 - x 0) (x 5 - x 0), h5c, g5]
    have hc := real_inner_comm (x 4 - x 0) (x 5 - x 0)
    linarith
  have hBC : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg hs.le (neg_nonneg.mpr hc), mul_pos (show (0:ℝ) < s + t - 1 by linarith) hB]
  have hbb : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ := real_inner_self_pos.mpr (ne (by decide : (2 : Fin 7) ≠ 5))
  have hpp : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := real_inner_self_pos.mpr (ne (by decide : (5 : Fin 7) ≠ 3))
  -- facet function values
  have fz : ∀ T : Fin 9, ∀ q : Fin 7, q ∈ s0x_S24 T → F.f T (x q) = 0 := fun T q h => F.zero T q h
  have fn : ∀ T : Fin 9, ∀ q : Fin 7, q ∉ s0x_S24 T → F.f T (x q) < 0 := fun T q h => F.neg T q h
  have f4_25 : F.f 4 (x 2) = F.f 4 (x 5) := by
    have h := F.hN 4 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 4 (x 6) (x 4), fz 4 6 (by decide), fz 4 4 (by decide)] at h
    linarith
  have f4_3 : F.f 4 (x 3) = t * F.f 4 (x 5) := by
    have h := F.hN 4 (x 3) (x 0)
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 4 (x 4) (x 0),
      ← F.hN 4 (x 5) (x 0), fz 4 0 (by decide), fz 4 4 (by decide)] at h
    linarith
  have r7 : F.f 7 (x 5) = (1 + r) * F.f 7 (x 4) := by
    have h := F.hN 7 (x 2) (x 5)
    rw [e25, real_inner_smul_right, ← F.hN 7 (x 6) (x 4), fz 7 2 (by decide), fz 7 6 (by decide)] at h
    linarith
  have f7_3 : F.f 7 (x 3) - F.f 7 (x 0) = s * (F.f 7 (x 4) - F.f 7 (x 0)) + t * (F.f 7 (x 5) - F.f 7 (x 0)) := by
    have h := F.hN 7 (x 3) (x 0)
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 7 (x 4) (x 0),
      ← F.hN 7 (x 5) (x 0)] at h
    exact h
  have hf7 : F.f 7 (x 0) < F.f 7 (x 5) := by
    have n0 := fn 7 0 (by decide)
    have n4 := fn 7 4 (by decide)
    rw [fz 7 3 (by decide), r7] at f7_3
    have e : (s + t - 1) * ((1 + r) * F.f 7 (x 4) - F.f 7 (x 0)) = -F.f 7 (x 4) * (s + (1 - s) * (1 + r)) := by
      linear_combination (-1 : ℝ) * f7_3
    have hp : 0 < s + (1 - s) * (1 + r) := by linarith [mul_pos (sub_pos.mpr hs1) hρ]
    have h2 : 0 < -F.f 7 (x 4) * (s + (1 - s) * (1 + r)) := mul_pos (by linarith) hp
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ s + t - 1 by linarith)
      (show (1 + r) * F.f 7 (x 4) - F.f 7 (x 0) ≤ 0 by linarith)
    linarith
  -- level-1 / level-2 data
  have lin : ∀ (y : ℝ³) (e : ℝ), ⟪y, r25bbl_uK23 x e⟫ = ⟪y, x 2 - x 3⟫ + e * ⟪y, x 6 - x 3⟫ := by
    intro y e; simp only [r25bbl_uK23, inner_add_right, real_inner_smul_right]
  have ev := fun (a b : ℝ³) (h : ⟪a, x 2 - x 3⟫ < ⟪b, x 2 - x 3⟫) =>
    r25bbl_ev_lt a b (x 2 - x 3) (x 6 - x 3) h
  have ptlt : ∀ a b : Fin 7, 0 < ⟪x b - x a, x 2 - x 3⟫ → ⟪x a, x 2 - x 3⟫ < ⟪x b, x 2 - x 3⟫ := by
    intro a b h; rw [inner_sub_left] at h; linarith
  have E4 := ev (F.N 4) 0 (by
    rw [inner_zero_left, F.inner_sub, f4_25, f4_3]
    linarith only [fn 4 5 (by decide), mul_pos (sub_pos.mpr ht1) (neg_pos.mpr (fn 4 5 (by decide)))])
  have E3 := ev (F.N 3) 0 (by
    rw [inner_zero_left, F.inner_sub, fz 3 3 (by decide)]; linarith [fn 3 2 (by decide)])
  have E8 := ev (F.N 8) 0 (by
    rw [inner_zero_left, F.inner_sub, fz 8 3 (by decide)]; linarith [fn 8 2 (by decide)])
  have E2 := ev 0 (F.N 2) (by
    rw [inner_zero_left, q2, L3]; exact mul_pos hc2 hpp)
  have E5 := ev 0 (F.N 5) (by
    rw [inner_zero_left, F.inner_sub, fz 5 2 (by decide)]; linarith [fn 5 3 (by decide)])
  have D02 := ev (x 0) (x 2) (ptlt 0 2 (by rw [L1]; exact hbb))
  have D06 := ev (x 0) (x 6) (ptlt 0 6 (by rw [L2]; linarith))
  have N26 := r25bbl_ev_ne (x 2) (x 6) (x 2 - x 3) (x 6 - x 3) (by
    intro h
    have : ⟪x 6 - x 2, x 2 - x 3⟫ = 0 := by rw [inner_sub_left]; linarith
    have h2 : ⟪x 6 - x 0, x 2 - x 3⟫ - ⟪x 2 - x 0, x 2 - x 3⟫ = 0 := by
      rw [← inner_sub_left, show x 6 - x 0 - (x 2 - x 0) = x 6 - x 2 by abel]; exact this
    rw [L1, L2] at h2
    exact hinj (by linarith))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ⟪F.N 7, r25bbl_uK23 x ε⟫ = 0 ∧
      R25bbLetAt_A7 F (r25bbl_uK23 x ε) := by
    filter_upwards [E4, E3, E8, E2, E5, D02, D06, N26, self_mem_nhdsWithin] with
      ε e4 e3 e8 e2 e5 d02 d06 n26 hε
    have hε : 0 < ε := hε
    have e4' : ⟪F.N 4, r25bbl_uK23 x ε⟫ < 0 := by rw [inner_zero_left] at e4; exact e4
    have e3' : ⟪F.N 3, r25bbl_uK23 x ε⟫ < 0 := by rw [inner_zero_left] at e3; exact e3
    have e8' : ⟪F.N 8, r25bbl_uK23 x ε⟫ < 0 := by rw [inner_zero_left] at e8; exact e8
    have e2' : 0 < ⟪F.N 2, r25bbl_uK23 x ε⟫ := by rw [inner_zero_left] at e2; exact e2
    have e5' : ⟪F.N 5, r25bbl_uK23 x ε⟫ ≠ 0 := by
      rw [inner_zero_left] at e5; exact ne_of_gt e5
    have e6' : ⟪F.N 6, r25bbl_uK23 x ε⟫ < 0 := by
      rw [lin, F.inner_sub 6 2 3, F.inner_sub 6 6 3, fz 6 2 (by decide), fz 6 3 (by decide)]
      linarith only [mul_neg_of_pos_of_neg hε (fn 6 6 (by decide))]
    have e1' : 0 < ⟪F.N 1, r25bbl_uK23 x ε⟫ := by
      have h1 : 0 < ⟪F.N 1, x 6 - x 3⟫ := by
        rw [F.inner_sub 1 6 3, fz 1 6 (by decide)]; linarith [fn 1 3 (by decide)]
      rw [lin]; linarith [mul_pos hε h1]
    have hN7 : ⟪F.N 7, r25bbl_uK23 x ε⟫ = 0 := by
      rw [lin, F.inner_sub 7 2 3, F.inner_sub 7 6 3, fz 7 2 (by decide), fz 7 3 (by decide),
        fz 7 6 (by decide)]; ring
    have d50 : ⟪x 5, r25bbl_uK23 x ε⟫ < ⟪x 0, r25bbl_uK23 x ε⟫ := by
      rw [← sub_pos, ← inner_sub_left, lin, R0, R1]
      linarith only [mul_pos hε hBC]
    have d02' : ⟪x 0, r25bbl_uK23 x ε⟫ < ⟪x 2, r25bbl_uK23 x ε⟫ := d02
    have d06' : ⟪x 0, r25bbl_uK23 x ε⟫ < ⟪x 6, r25bbl_uK23 x ε⟫ := d06
    have n26' : ⟪x 2, r25bbl_uK23 x ε⟫ ≠ ⟪x 6, r25bbl_uK23 x ε⟫ := n26
    exact ⟨hε, hN7, e4', e6', e8', e2', e3', e1', e5', d50, d02', d06', n26', hf7, hoff⟩
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨ε, hε⟩

/-- The K23 view gives a `FaceChordView` on facet 236 (rim 0 6 2 5 = 0 5 2 6 reversed, chord 2-6). -/
theorem r25bbl_K23_fcv (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hK : ⟪x 5 - x 4, x 5 - x 3⟫ < ⟪x 6 - x 4, x 2 - x 5⟫)
    (hinj : ⟪x 6 - x 4, x 2 - x 5⟫ - ⟪x 2 - x 5, x 2 - x 5⟫ ≠ ⟪x 5 - x 4, x 5 - x 3⟫)
    (hN1 : 0 ≤ ⟪F.N 1, x 2 - x 3⟫)
    (hoff : r25bbl_hoff F 7 6 2 0) : FaceChordView F 7 := by
  obtain ⟨ε, -, hnu, hL⟩ := r25bbl_K23_anchor F h4 h5 hra hb he hr5 hQ hK hinj hN1 hoff
  exact r25bbl_fcv_A7_at F _ hnu hL

end Minimality.T24.OSpec
