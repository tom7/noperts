module

public import Minimality.Type24OffOB1SpineA5e

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part f (job SPINEA5I)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5I.  The hypothesis `ZP : ⟪x 5 - x 1, d⟫ > 0` of `spa5_v1_up_geom`
is FALSE on locus points (SPINEA5H); it is replaced by the depth letters `w : z6 < z2` and `B : z0 < z5`
(`d = x 3 - x 6`, `z v = ⟪x v, d⟫`), both SAMPLED (4415 / 4415 exact locus points), not yet derived.
* `spa5_Q` (pure real, Lemma Q): facet signs at `x 1` (faces 0, 3, 7), `s > 0`, `w`, `B`:
  `z0 ≤ z1 → z1 < z2 ∨ z3 < z2`;
* `spa5_N02_Q`, `spa5_N24_Q`: the V1 rim clauses N02, N24 (under `L_up`) from Lemma Q;
* `spa5_cramer`, `spa5_abc`: the frame `x 1 - x 0 = a e4 + b e5 + c1 e6` and the sign facts from faces 0, 1, 2, 3, 7;
* `spa5_v1_up_geom'`: `spa5_v1_up_geom` with ZP replaced by `w` and `B`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}
open Minimality.LexCell Minimality.T24.ViewGen

/-- Lemma Q (pure real, SPINEA5I section 2). -/
theorem spa5_Q {a b c1 α β s t A B C : ℝ} (hc1 : 0 < c1) (h4 : α * c1 < a) (h5 : b < β * c1)
    (h6 : a * β - b * α < 0) (hα : α < 0) (hβ : 0 < β) (hs : 0 < s)
    (cut : β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1)) < 0)
    (hB : 0 < B) (hw : 0 < α * A + β * B) (h1 : 0 ≤ a * A + b * B + c1 * C) :
    a * A + b * B + c1 * C < α * A + β * B + C ∨ s * A + t * B < α * A + β * B + C := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h2, h3⟩ := hcon
  have I : (a * A + b * B + c1 * C) - c1 * (α * A + β * B + C) = (a - α * c1) * A + (b - β * c1) * B := by ring
  have II : β * ((a * A + b * B + c1 * C) - c1 * (α * A + β * B + C)) =
      (a * β - b * α) * A + (b - β * c1) * (α * A + β * B) := by ring
  have III : ((a * A + b * B + c1 * C) - (α * A + β * B + C)) +
      (c1 - 1) * ((s * A + t * B) - (α * A + β * B + C)) =
      (a - α * c1 + s * (c1 - 1)) * A + (b - β * c1 + t * (c1 - 1)) * B := by ring
  have IV : β * ((a - α * c1 + s * (c1 - 1)) * A + (b - β * c1 + t * (c1 - 1)) * B) =
      (β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1))) * A +
        (b - β * c1 + t * (c1 - 1)) * (α * A + β * B) := by ring
  have ha : 0 < a - α * c1 := by linarith
  have hb : b - β * c1 < 0 := by linarith
  rcases le_or_gt c1 1 with hc | hc
  · have L : 0 ≤ (a * A + b * B + c1 * C) - c1 * (α * A + β * B + C) := by
      nlinarith [mul_nonneg hc1.le (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hc) h1]
    rcases le_total A 0 with hA | hA
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hA, mul_neg_of_neg_of_pos hb hB]
    · have : β * ((a * A + b * B + c1 * C) - c1 * (α * A + β * B + C)) ≥ 0 := by positivity
      nlinarith [mul_nonneg (neg_nonneg.2 h6.le) hA, mul_neg_of_neg_of_pos hb hw]
  · have hP : 0 < a - α * c1 + s * (c1 - 1) := by nlinarith [mul_pos hs (sub_pos.2 hc)]
    have hQ : b - β * c1 + t * (c1 - 1) < 0 := by
      by_contra hq
      push Not at hq
      nlinarith [mul_nonneg (neg_nonneg.2 hα.le) hq, mul_pos hβ hP]
    have L : 0 ≤ ((a * A + b * B + c1 * C) - (α * A + β * B + C)) +
      (c1 - 1) * ((s * A + t * B) - (α * A + β * B + C)) := by
      nlinarith [mul_nonneg (sub_pos.2 hc).le (sub_nonneg.2 h3)]
    rcases le_total A 0 with hA | hA
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hP.le hA, mul_neg_of_neg_of_pos hQ hB]
    · have : 0 ≤ β * (((a * A + b * B + c1 * C) - (α * A + β * B + C)) +
        (c1 - 1) * ((s * A + t * B) - (α * A + β * B + C))) := by positivity
      nlinarith [mul_nonneg (neg_nonneg.2 cut.le) hA, mul_neg_of_neg_of_pos hQ hw]

theorem spa5_N02_Q {z0 z1 z2 z3 z4 : ℝ} (h : z0 ≤ z1 → z1 < z2 ∨ z3 < z2) :
    z4 < z0 ∨ z1 < z0 ∨ z1 < z2 ∨ z3 < z2 := by
  rcases lt_or_ge z1 z0 with h1 | h1
  · exact Or.inr (Or.inl h1)
  · tauto

theorem spa5_N24_Q {z0 z1 z2 z3 z4 : ℝ} (h : z0 ≤ z1 → z1 < z2 ∨ z3 < z2)
    (hL : z0 < z4 ∨ z0 < z1) : z1 < z2 ∨ z3 < z2 ∨ z0 < z4 := by
  rcases hL with hL | hL
  · exact Or.inr (Or.inr hL)
  · rcases h hL.le with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)


set_option maxHeartbeats 1000000 in
theorem spa5_abc {a b c1 α β s t n4 n5 n6 k4 k5 k2 u1 u6 v3 v4 h0 h4 h5 h1 : ℝ}
    (hα : α < 0) (hβ : 0 < β) (ht : 0 < t)
    (hn4 : n4 < 0) (hn5 : n5 < 0) (hn6 : n6 < 0)
    (e0a : a * n4 + b * n5 + c1 * n6 = 0) (e0b : α * n4 + β * n5 = -n6)
    (hk4 : k4 < 0) (hk2 : k2 < 0) (e1a : a * k4 + b * k5 = 0) (e1b : α * k4 + β * k5 = k2)
    (hu1 : u1 < 0) (hu6 : u6 < 0) (e3 : u1 = c1 * u6)
    (hv3 : v3 < 0) (hv4 : v4 < 0) (e2 : v3 = s * v4)
    (hh0 : h0 < 0) (hh1 : h1 < 0)
    (e7a : α * (h4 - h0) + β * (h5 - h0) = 0) (e7b : -h0 = s * (h4 - h0) + t * (h5 - h0))
    (e7c : h1 - h0 = a * (h4 - h0) + b * (h5 - h0) + c1 * (-h0)) :
    0 < c1 ∧ 0 < s ∧ α * c1 < a ∧ b < β * c1 ∧ a * β - b * α < 0 ∧
      β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1)) < 0 := by
  have hc1 : 0 < c1 := by nlinarith [mul_pos_of_neg_of_neg hu1 hu6]
  have hs : 0 < s := by nlinarith [mul_pos_of_neg_of_neg hv3 hv4]
  have id0 : (a * β - b * α) * n4 = (b - β * c1) * n6 := by linear_combination β * e0a - b * e0b
  have id1 : (a * β - b * α) * k4 = -b * k2 := by linear_combination β * e1a - b * e1b
  have p1 : (a - α * c1) * n4 + (b - β * c1) * n5 = 0 := by linear_combination e0a - c1 * e0b
  have hQ : b - β * c1 < 0 := by
    by_contra hq
    push Not at hq
    have hb : 0 < b := by nlinarith [mul_pos hβ hc1]
    have i1 : (a * β - b * α) < 0 := by nlinarith [mul_pos hb (neg_pos.2 hk2)]
    nlinarith [mul_nonneg hq (neg_nonneg.2 hn6.le)]
  have hAB : a * β - b * α < 0 := by
    have h1 : 0 < (a * β - b * α) * n4 := by rw [id0]; exact mul_pos_of_neg_of_neg hQ hn6
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos h hn4.le; linarith
  have hP : α * c1 < a := by
    have h1 := mul_pos_of_neg_of_neg hQ hn5
    by_contra h; push Not at h
    have h2 : a - α * c1 ≤ 0 := by linarith
    have := mul_nonneg_of_nonpos_of_nonpos h2 hn4.le
    linarith
  refine ⟨hc1, hs, hP, by linarith, hAB, ?_⟩
  have m4pos : 0 < h4 - h0 := by
    have h1 : 0 < β * (-h0) := mul_pos hβ (by linarith)
    have e : β * (-h0) = (h4 - h0) * (s * β - t * α) := by
      linear_combination β * e7b + t * e7a
    have hk : 0 < s * β - t * α := by have := add_pos (mul_pos hs hβ) (mul_pos ht (neg_pos.2 hα)); linarith
    rw [e] at h1
    by_contra hm; push Not at hm
    have := mul_nonpos_of_nonpos_of_nonneg hm hk.le
    exact absurd h1 (not_lt.2 this)
  have e : β * h1 = (h4 - h0) * (β * (a + s * (c1 - 1)) - α * (b + t * (c1 - 1))) := by
    linear_combination β * e7c + (b - (1 - c1) * t) * e7a - (1 - c1) * β * e7b
  by_contra hc
  push Not at hc
  have := mul_nonneg m4pos.le hc
  have := mul_neg_of_pos_of_neg hβ hh1
  linarith


theorem spa5_cramer {e4 e5 e6 v : ℝ³} (hK : det3 e4 e5 e6 ≠ 0) :
    ∃ a b c : ℝ, v = a • e4 + b • e5 + c • e6 := by
  refine ⟨det3 v e5 e6 / det3 e4 e5 e6, det3 e4 v e6 / det3 e4 e5 e6, det3 e4 e5 v / det3 e4 e5 e6, ?_⟩
  ext i
  have key : det3 e4 e5 e6 * v i = det3 v e5 e6 * e4 i + det3 e4 v e6 * e5 i + det3 e4 e5 v * e6 i := by
    fin_cases i <;>
    · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      ring
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  linarith

set_option maxHeartbeats 1000000 in
theorem spa5_v1_up_geom' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (hUP : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hL : ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 1, x 3 - x 6⟫)
    (hw : ⟪x 6, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (hB : ⟪x 0, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫) :
    Gen.LexAny F := by
  have h43 := spa5_z43_geom hT hn hd ht hst hdec
  have hab := spa5_beta_ge_one' hT hn hNT hd
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨a, b, c1, hx1⟩ := spa5_cramer (v := x 1 - x 0) hD
  have rel1 : ∀ t' : Fin 9, F.f t' (x 1) - F.f t' (x 0) = a * (F.f t' (x 4) - F.f t' (x 0)) +
      b * (F.f t' (x 5) - F.f t' (x 0)) + c1 * (F.f t' (x 6) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hx1
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have rel2 : ∀ t' : Fin 9, F.f t' (x 2) - F.f t' (x 6) = α * (F.f t' (x 4) - F.f t' (x 0)) +
      β * (F.f t' (x 5) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hd
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have rel3 : ∀ t' : Fin 9, F.f t' (x 3) - F.f t' (x 0) = s * (F.f t' (x 4) - F.f t' (x 0)) +
      t * (F.f t' (x 5) - F.f t' (x 0)) := by
    intro t'
    have := congrArg (fun w => ⟪F.N t', w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  have z0 := F.zero 0 0 (by decide); have z1 := F.zero 0 1 (by decide); have z2 := F.zero 0 2 (by decide)
  have y0 := F.zero 1 0 (by decide); have y1 := F.zero 1 1 (by decide); have y6 := F.zero 1 6 (by decide)
  have w3 := F.zero 3 0 (by decide); have w4 := F.zero 3 4 (by decide); have w5 := F.zero 3 5 (by decide)
  have w33 := F.zero 3 3 (by decide)
  have v0 := F.zero 2 0 (by decide); have v2 := F.zero 2 2 (by decide); have v5 := F.zero 2 5 (by decide)
  have u2 := F.zero 7 2 (by decide); have u3 := F.zero 7 3 (by decide); have u6 := F.zero 7 6 (by decide)
  have r1 := rel1 0; have r2 := rel2 0; have r3 := rel1 1; have r4 := rel2 1
  have r5 := rel1 3; have r6 := rel3 2; have r7 := rel2 7; have r8 := rel3 7; have r9 := rel1 7
  simp only [z0, z1, z2, y0, y1, y6, w3, w4, w5, v0, v5, u2, u3, u6, sub_zero, zero_sub] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  have sg := spa5_abc (a := a) (b := b) (c1 := c1) (α := α) (β := β) (s := s) (t := t)
    (n4 := F.f 0 (x 4)) (n5 := F.f 0 (x 5)) (n6 := F.f 0 (x 6)) (k4 := F.f 1 (x 4)) (k5 := F.f 1 (x 5))
    (k2 := F.f 1 (x 2)) (u1 := F.f 3 (x 1)) (u6 := F.f 3 (x 6)) (v3 := F.f 2 (x 3)) (v4 := F.f 2 (x 4))
    (h0 := F.f 7 (x 0)) (h4 := F.f 7 (x 4)) (h5 := F.f 7 (x 5)) (h1 := F.f 7 (x 1))
    (by linarith [hab.1]) (by linarith [hab.2]) ht
    (F.neg 0 4 (by decide)) (F.neg 0 5 (by decide)) (F.neg 0 6 (by decide))
    (by linarith) (by linarith)
    (F.neg 1 4 (by decide)) (F.neg 1 2 (by decide))
    (by linarith) (by linarith)
    (F.neg 3 1 (by decide)) (F.neg 3 6 (by decide)) (by linarith)
    (F.neg 2 3 (by decide)) (F.neg 2 4 (by decide)) (by linarith)
    (F.neg 7 0 (by decide)) (F.neg 7 1 (by decide))
    (by linarith) (by linarith) (by linarith)
  obtain ⟨hc1, hs0, hP, hb1, hAB, cut⟩ := sg
  have iz1 := congrArg (fun w => ⟪w, x 3 - x 6⟫) hx1
  have iz2 := congrArg (fun w => ⟪w, x 3 - x 6⟫) hd
  have iz3 := congrArg (fun w => ⟪w, x 3 - x 6⟫) hdec
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at iz1 iz2 iz3
  have hQ : ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫ →
      ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∨ ⟪x 3, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
    intro h1
    have key := spa5_Q (A := ⟪x 4, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫) (B := ⟪x 5, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫)
      (C := ⟪x 6, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫) hc1 hP hb1 hAB (by linarith [hab.1]) (by linarith [hab.2]) hs0 cut
      (by linarith) (by linarith) (by linarith)
    rcases key with h | h
    · left; linarith
    · right; linarith
  have N02 := spa5_N02_Q (z4 := ⟪x 4, x 3 - x 6⟫) hQ
  refine spa5_v1_geom hT hn hNT hd hdec (fun _ => ?_) (fun h => absurd h (not_lt.2 hUP))
  refine spa5_robUni5 (z := fun i : ZMod 5 => ⟪x (rimV1u i), x 3 - x 6⟫) h43 N02 ?_ ?_
  · rcases hL with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · exact spa5_N24_Q hQ hL

end Minimality.T24.OSpec
