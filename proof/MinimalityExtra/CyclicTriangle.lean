module

public import MinimalityExtra.TipPiercing
public import MinimalityExtra.ThirdTurnMirrors
public import MinimalityExtra.FamilyDomain
public import MinimalityExtra.OuterFaceOrder
public import MinimalityExtra.DistortedTriangle

/-!
# A tip and two triangles: conclusions for all lengths and angles

The solid has the faces of an octahedron with a cap, as in `TipPiercing.lean`. Its shape is given by the coordinates `q i j` in the basis of the three edges at the tip. The products of these edges are arbitrary.

- `Solid.sides'`: more edges of outlines.
- `Solid.level_or`, `Solid.central`: if the three piercing numbers have the sum `1`, there is a view with three quadrilaterals next to it, and the three edges at the tip have the same height there.
- `Solid.facing`, `two_views`: two views with the same quadrilateral outline. The ratio of two heights grows too much between them.
- `Solid.pentagon'`, `cyclic`: if the coordinates of the second triangle are a cyclic matrix, one more outline shows that the solid has a third of a turn. So the theorem on twisted Septoperts applies.
- `Shape`: the conditions for the faces in terms of the coordinates.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipPiercing

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## More edges of outlines -/

theorem det_first (p q r : ℝ³) (a b c a' b' c' : ℝ) :
    det3 p (a • p + b • q + c • r) (a' • p + b' • q + c' • r - (a • p + b • q + c • r)) = (b * c' - c * b') * det3 p q r := by
  simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det_second (p q r : ℝ³) (a b c a' b' c' : ℝ) :
    det3 q (a • p + b • q + c • r) (a' • p + b' • q + c' • r - (a • p + b • q + c • r)) = (c * a' - a * c') * det3 p q r := by
  simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- In two of the rows, the product of the diagonal coordinates is smaller. -/
theorem Cap.minors (H : Cap x q t f) : q 1 1 * q 2 2 < q 1 2 * q 2 1 ∧ q 2 2 * q 0 0 < q 2 0 * q 0 2 := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨-, c02⟩, ⟨-, c12⟩, c20, c21⟩ := H.excess
  obtain ⟨⟨p00, -, -⟩, ⟨-, p11, p12⟩, p20, -, p22⟩ := H.pos
  generalize q 0 0 + q 0 1 + q 0 2 - 1 = r₀ at *
  generalize q 1 0 + q 1 1 + q 1 2 - 1 = r₁ at *
  generalize q 2 0 + q 2 1 + q 2 2 - 1 = r₂ at *
  constructor
  · have := mul_lt_mul'' c21 c12 (mul_pos R2 p11).le (mul_pos R1 p22).le
    exact lt_of_mul_lt_mul_left (by linarith : (r₁ * r₂) * (q 1 1 * q 2 2) < (r₁ * r₂) * (q 1 2 * q 2 1)) (mul_pos R1 R2).le
  · have := mul_lt_mul'' c20 c02 (mul_pos R2 p00).le (mul_pos R0 p22).le
    exact lt_of_mul_lt_mul_left (by linarith : (r₀ * r₂) * (q 2 2 * q 0 0) < (r₀ * r₂) * (q 2 0 * q 0 2)) (mul_pos R0 R2).le

theorem Solid.sides' (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (u v : ℝ³) :
    ((0 < ⟪f 0, u⟫ ∨ ⟪f 0, u⟫ = 0 ∧ 0 < ⟪f 0, v⟫) → (⟪t 0, u⟫ < 0 ∨ ⟪t 0, u⟫ = 0 ∧ ⟪t 0, v⟫ < 0) → Side x u v 1 2) ∧
    ((0 < ⟪g 1, u⟫ ∨ ⟪g 1, u⟫ = 0 ∧ 0 < ⟪g 1, v⟫) → (⟪f 2, u⟫ < 0 ∨ ⟪f 2, u⟫ = 0 ∧ ⟪f 2, v⟫ < 0) → Side x u v 5 1) ∧
    ((0 < ⟪g 0, u⟫ ∨ ⟪g 0, u⟫ = 0 ∧ 0 < ⟪g 0, v⟫) → (⟪f 2, u⟫ < 0 ∨ ⟪f 2, u⟫ = 0 ∧ ⟪f 2, v⟫ < 0) → Side x u v 0 5) ∧
    ((0 < ⟪t 1, u⟫ ∨ ⟪t 1, u⟫ = 0 ∧ 0 < ⟪t 1, v⟫) → (⟪t 2, u⟫ < 0 ∨ ⟪t 2, u⟫ = 0 ∧ ⟪t 2, v⟫ < 0) → Side x u v 6 0) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := H.next
  obtain ⟨-, -, -, -, p22⟩ := H.pos
  have b10 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  have b01 := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have dc := fun a b c => det_comb (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) a b c
  have s12 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have s51 : x 1 - x 5 = (-q 2 0) • (x 0 - x 6) + (1 - q 2 1) • (x 1 - x 6) + (-q 2 2) • (x 2 - x 6) := by
    rw [show x 1 - x 5 = (x 1 - x 6) - (x 5 - x 6) by abel, H.a2]; module
  have s05 : x 5 - x 0 = (q 2 0 - 1) • (x 0 - x 6) + q 2 1 • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by
    rw [show x 5 - x 0 = (x 5 - x 6) - (x 0 - x 6) by abel, H.a2]; module
  have s60 : x 0 - x 6 = (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  refine ⟨fun a b => ⟨_, _, _, _, H.f0, H.t0, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g1, H.f2, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g0, H.f2, by decide, ?_, a, b⟩,
    fun a b => ⟨_, _, _, _, H.t1, H.t2, by decide, ?_, a, b⟩⟩
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.f0 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
    rw [s12, (dc _ _ _).2.1, h1, H.nt0, e2]; linarith
  · refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.g1 (by decide) (by decide)) (inner_eq H.f2 (by decide) (by decide)) ?_
    rw [s51, (dc _ _ _).2.2, H.ng1, H.nf2, h3]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos p22 hD])
  · refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.g0 (by decide) (by decide)) (inner_eq H.f2 (by decide) (by decide)) ?_
    rw [s05, (dc _ _ _).2.2, H.ng0, H.nf2, h3]; exact mul_pos (by linarith) (mul_pos p22 hD)
  · have k : det3 (x 1 - x 6) (x 2 - x 6) (x 0 - x 6) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by simp only [det3]; ring
    refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t1 (by decide) (by decide)) (inner_eq H.t2 (by decide) (by decide)) ?_
    rw [k, H.nt1, H.nt2, e4, e6]; linarith

/-- Two sides of the face `x 3`, `x 4`, `x 5`. -/
theorem Solid.sides_top (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1) (u v : ℝ³) :
    ((0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, v⟫) → (⟪g 0, u⟫ < 0 ∨ ⟪g 0, u⟫ = 0 ∧ ⟪g 0, v⟫ < 0) → Side x u v 4 5) ∧
    ((0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, v⟫) → (⟪g 1, u⟫ < 0 ∨ ⟪g 1, u⟫ = 0 ∧ ⟪g 1, v⟫ < 0) → Side x u v 5 3) := by
  obtain ⟨k1, k2⟩ := H.minors
  have m4 : ⟪m, x 4 - x 6⟫ = 1 := (same hm (i := 3) (by decide) (by decide)).trans nm
  have m5 : ⟪m, x 5 - x 6⟫ = 1 := (same hm (i := 3) (by decide) (by decide)).trans nm
  have m0 := (less hm (i := 3) (j := 0) (by decide) (by decide)).trans_eq nm
  have m1 := (less hm (i := 3) (j := 1) (by decide) (by decide)).trans_eq nm
  have g04 : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
  have g15 : ⟪g 1, x 5 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  refine ⟨fun a b => ⟨_, _, _, _, hm, H.g0, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, hm, H.g1, by decide, ?_, a, b⟩⟩
  · refine orient (p := x 0 - x 6) (q := x 4 - x 6) (inner_eq hm (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    rw [g04, m4, H.ng0, show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, H.a1, H.a2, det_first]
    exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hD)
  · refine orient (p := x 1 - x 6) (q := x 5 - x 6) (inner_eq hm (by decide) (by decide)) (inner_eq H.g1 (by decide) (by decide)) ?_
    rw [g15, m5, H.ng1, show x 3 - x 5 = (x 3 - x 6) - (x 5 - x 6) by abel, H.a2, H.a0, det_second]
    exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hD)

theorem not_neg (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ¬ IsLocallyRupert (Finset.univ.image fun i => -x i) := fun h => hN (of_neg h)

/-! ## The central view -/

theorem Solid.level_or_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {u : ℝ³}
    (ht : ∀ i, ⟪t i, u⟫ < 0) (hf : ∀ i, ⟪f i, u⟫ = 0) (h1 : 0 < ⟪g 1, u⟫) (h2 : 0 < ⟪g 2, u⟫) :
    (⟪x 1 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ ∧ ⟪x 2 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫) ∨ (⟪x 3 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 3 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫) := by
  obtain ⟨⟨a1, a2, a3⟩, -, ⟨c0, c1, c2⟩, -⟩ := H.next
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at h1; exact lt_irrefl _ h1
  obtain ⟨v, hv⟩ : ∃ v, v = (2 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have v0 : ⟪f 0, v⟫ < 0 := by rw [hv, comb, H.nf0, a1]; linarith
  have v1 : 0 < ⟪f 1, v⟫ := by rw [hv, comb, H.nf1, a2]; linarith
  have v2 : 0 < ⟪f 2, v⟫ := by rw [hv, comb, H.nf2, a3]; linarith
  obtain ⟨m1, m2, m3, m4, -⟩ := H.sides hD u v
  by_contra! k
  refine hN (rim4 (v := v) H.injective hu 0 1 3 2 (by decide) (m1 (.inr ⟨hf 2, v2⟩) (.inl (ht 2))) (m2 (.inl h1) (.inr ⟨hf 0, v0⟩)) (m3 (.inl h2) (.inr ⟨hf 0, v0⟩))
    (m4 (.inr ⟨hf 1, v1⟩) (.inl (ht 1))) ?_ ?_)
  · intro a b _ _; exact absurd (k.1 a) (not_lt.2 b)
  · intro _ a _ b; exact absurd (k.2 a) (not_lt.2 b)

theorem Solid.level_or (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {u : ℝ³}
    (ht : ∀ i, ⟪t i, u⟫ < 0) (hf : ∀ i, ⟪f i, u⟫ = 0) (h1 : 0 < ⟪g 1, u⟫) (h2 : 0 < ⟪g 2, u⟫) :
    (⟪x 1 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ ∧ ⟪x 2 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫) ∨ (⟪x 3 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 3 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have := H.neg.level_or_aux (u := -u) (by simp only [neg_sub', det_neg]; linarith) (not_neg hN) (fun i => by rw [inner_neg_neg]; exact ht i) (fun i => by rw [inner_neg_neg]; exact hf i)
      (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
    simpa only [neg_sub', inner_neg_neg] using this
  · exact H.level_or_aux hD hN ht hf h1 h2

/-- **The central view.** Three quadrilaterals are next to it. In the one with the diagonal from `x 0` to `x 3`, this diagonal is in front. -/
theorem Solid.central (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {c : Fin 3 → ℝ} (hc : ∀ i, c i * (q i 0 + q i 1 + q i 2 - 1) = q i i)
    (hs : c 0 + c 1 + c 2 = 1) {u : ℝ³} (hu : u = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6)) :
    ⟪x 1 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ ∧ ⟪x 2 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨c01, c02⟩, -⟩ := H.excess
  obtain ⟨⟨p00, p01, p02⟩, ⟨-, p11, -⟩, -, -, p22⟩ := H.pos
  obtain ⟨⟨a1, a2, a3⟩, ⟨d0, d1, d2⟩, -⟩ := H.next
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have k0 : 0 < c 0 := pos_of_mul_pos_left (by rw [hc0]; exact p00) R0.le
  have k1 : 0 < c 1 := pos_of_mul_pos_left (by rw [hc1]; exact p11) R1.le
  have k2 : 0 < c 2 := pos_of_mul_pos_left (by rw [hc2]; exact p22) R2.le
  have w1 : 0 < q 0 1 - (q 0 0 + q 0 1 + q 0 2 - 1) * c 1 := by
    refine pos_of_mul_pos_left (b := q 1 0 + q 1 1 + q 1 2 - 1) ?_ R1.le
    linarith only [c01, congrArg (fun y => (q 0 0 + q 0 1 + q 0 2 - 1) * y) hc1]
  have w2 : 0 < q 0 2 - (q 0 0 + q 0 1 + q 0 2 - 1) * c 2 := by
    refine pos_of_mul_pos_left (b := q 2 0 + q 2 1 + q 2 2 - 1) ?_ R2.le
    linarith only [c02, congrArg (fun y => (q 0 0 + q 0 1 + q 0 2 - 1) * y) hc2]
  have b12 := (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1
  have b21 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have g1 : ⟪g 1, x 3 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  have g2 : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
  have c3 : ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ + q 0 1 * ⟪x 1 - x 6, u⟫ + q 0 2 * ⟪x 2 - x 6, u⟫ := by rw [H.a0, comb']
  have U' : ⟪u, u⟫ = c 0 * ⟪x 0 - x 6, u⟫ + c 1 * ⟪x 1 - x 6, u⟫ + c 2 * ⟪x 2 - x 6, u⟫ := by
    nth_rewrite 1 [hu]; rw [comb']
  rw [H.a0, comb, H.ng1] at g1
  rw [H.a0, comb, H.ng2] at g2
  have t0 : ⟪t 0, u⟫ < 0 := by rw [hu, comb, H.nt0, e1, e2]; linarith only [k0]
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  refine (H.level_or hN (u := u) ?_ ?_ ?_ ?_).elim id fun h => ?_
  · intro i; fin_cases i
    · exact t0
    · change ⟪t 1, u⟫ < 0; rw [hu, comb, H.nt1, e3, e4]; linarith only [k1]
    · change ⟪t 2, u⟫ < 0; rw [hu, comb, H.nt2, e5, e6]; linarith only [k2]
  · intro i; fin_cases i
    · change ⟪f 0, u⟫ = 0
      rw [hu, comb, H.nf0, a1]
      refine (mul_eq_zero.1 (?_ : q 0 0 * _ = 0)).resolve_left p00.ne'
      linear_combination c 0 * d0 - hc0 + q 0 0 * hs
    · change ⟪f 1, u⟫ = 0
      rw [hu, comb, H.nf1, a2]
      refine (mul_eq_zero.1 (?_ : q 1 1 * _ = 0)).resolve_left p11.ne'
      linear_combination c 1 * d1 - hc1 + q 1 1 * hs
    · change ⟪f 2, u⟫ = 0
      rw [hu, comb, H.nf2, a3]
      refine (mul_eq_zero.1 (?_ : q 2 2 * _ = 0)).resolve_left p22.ne'
      linear_combination c 2 * d2 - hc2 + q 2 2 * hs
  · rw [hu, comb, H.ng1]
    have m1 := mul_pos w2 (sub_pos.2 b12)
    refine pos_of_mul_pos_right (a := q 0 0 + q 0 1 + q 0 2 - 1) ?_ R0.le
    have : (q 0 0 + q 0 1 + q 0 2 - 1) * (c 0 * ⟪g 1, x 0 - x 6⟫ + c 1 * 1 + c 2 * ⟪g 1, x 2 - x 6⟫) = (q 0 2 - (q 0 0 + q 0 1 + q 0 2 - 1) * c 2) * (1 - ⟪g 1, x 2 - x 6⟫) := by
      linear_combination (⟪g 1, x 0 - x 6⟫ - 1) * hc0 + (q 0 0 + q 0 1 + q 0 2 - 1) * hs + g1
    rw [this]; exact m1
  · rw [hu, comb, H.ng2]
    have m1 := mul_pos w1 (sub_pos.2 b21)
    refine pos_of_mul_pos_right (a := q 0 0 + q 0 1 + q 0 2 - 1) ?_ R0.le
    have : (q 0 0 + q 0 1 + q 0 2 - 1) * (c 0 * ⟪g 2, x 0 - x 6⟫ + c 1 * ⟪g 2, x 1 - x 6⟫ + c 2 * 1) = (q 0 1 - (q 0 0 + q 0 1 + q 0 2 - 1) * c 1) * (1 - ⟪g 2, x 1 - x 6⟫) := by
      linear_combination (⟪g 2, x 0 - x 6⟫ - 1) * hc0 + (q 0 0 + q 0 1 + q 0 2 - 1) * hs + g2
    rw [this]; exact m1
  · exfalso
    obtain ⟨h1, h2⟩ := h
    have m1 := mul_nonneg w1.le (sub_nonneg.2 h1)
    have m2 := mul_nonneg w2.le (sub_nonneg.2 h2)
    have m3 := mul_pos R0 U
    rw [U'] at m3
    generalize hR : q 0 0 + q 0 1 + q 0 2 - 1 = R at *
    have m4 : (q 0 1 - R * c 1) + (q 0 2 - R * c 2) = 1 := by linear_combination hR - R * hs + hc0
    have m5 : (q 0 1 - R * c 1) * ⟪x 3 - x 6, u⟫ + (q 0 2 - R * c 2) * ⟪x 3 - x 6, u⟫ = ⟪x 3 - x 6, u⟫ := by rw [← add_mul, m4, one_mul]
    have m6 : R * c 0 * ⟪x 0 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ := by rw [← hc0]; ring
    linarith only [c3, m1, m2, m3, m5, m6]

/-- **The three edges at the tip have the same height.** -/
theorem Solid.equal_heights (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {c : Fin 3 → ℝ} (hc : ∀ i, c i * (q i 0 + q i 1 + q i 2 - 1) = q i i)
    (hs : c 0 + c 1 + c 2 = 1) {u : ℝ³} (hu : u = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6)) :
    ⟪x 0 - x 6, u⟫ = ⟪x 1 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ = ⟪x 2 - x 6, u⟫ := by
  have a := H.central hN hc hs hu
  have b := H.cycle.central (c := c ∘ ![1, 2, 0]) (u := u) (not_cycle hN) (fun i => by
    have := hc (![1, 2, 0] i)
    change c _ * (q _ 1 + q _ 2 + q _ 0 - 1) = _
    rw [← this]; ring) (by change c 1 + c 2 + c 0 = 1; linarith) (by rw [hu]; change _ = c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) + c 0 • (x 0 - x 6); abel)
  have d := H.cycle.cycle.central (c := (c ∘ ![1, 2, 0]) ∘ ![1, 2, 0]) (u := u) (not_cycle (not_cycle hN)) (fun i => by
    have := hc (![1, 2, 0] (![1, 2, 0] i))
    change c _ * (q _ 2 + q _ 0 + q _ 1 - 1) = _
    rw [← this]; ring) (by change c 2 + c 0 + c 1 = 1; linarith) (by rw [hu]; change _ = c 2 • (x 2 - x 6) + c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6); abel)
  have b1 : ⟪x 2 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ := b.1
  have b2 : ⟪x 0 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ := b.2
  have d2 : ⟪x 1 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫ := d.2
  exact ⟨le_antisymm b2 a.1, le_antisymm d2 b1⟩

/-! ## Two views with the same outline -/

theorem Solid.facing_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {u : ℝ³} (h0 : 0 < ⟪f 0, u⟫) (h0' : ⟪t 0, u⟫ = 0) (h1 : ⟪f 1, u⟫ < 0) (h2 : ⟪f 2, u⟫ < 0) (k0 : ⟪g 0, u⟫ < 0) (k1 : 0 < ⟪g 1, u⟫) (k2 : 0 < ⟪g 2, u⟫)
    (hmu : 0 < ⟪m, u⟫) :
    (⟪x 2 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 5 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 5 - x 6, u⟫ ≤ ⟪x 4 - x 6, u⟫) ∨
      (⟪x 1 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ ≤ ⟪x 5 - x 6, u⟫ ∧ ⟪x 4 - x 6, u⟫ ≤ ⟪x 5 - x 6, u⟫) := by
  have hu : u ≠ 0 := fun k => by rw [k, inner_zero_right] at k1; exact lt_irrefl _ k1
  obtain ⟨-, -, -, -, m2, -⟩ := H.sides hD u (x 0 - x 6)
  obtain ⟨m1, m4, -⟩ := H.sides' hD u (x 0 - x 6)
  obtain ⟨m3, -⟩ := H.sides_top hD hm nm u (x 0 - x 6)
  by_contra! k
  refine hN (rim4 (v := x 0 - x 6) H.injective hu 1 2 4 5 (by decide) (m1 (.inl h0) (.inr ⟨h0', by rw [H.nt0]; norm_num⟩)) (m2 (.inl k2) (.inl h1)) (m3 (.inl hmu) (.inl k0))
    (m4 (.inl k1) (.inl h2)) ?_ ?_)
  · intro a b _ d; exact absurd (k.1 a b) (not_lt.2 d)
  · intro a _ c d; exact absurd (k.2 a c) (not_lt.2 d)

/-- **The quadrilateral `x 1`, `x 2`, `x 4`, `x 5`.** The vertices `x 0` and `x 3` and the tip are inside. -/
theorem Solid.facing (H : Solid x q t f g) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {u : ℝ³} (h0 : 0 < ⟪f 0, u⟫) (h0' : ⟪t 0, u⟫ = 0) (h1 : ⟪f 1, u⟫ < 0) (h2 : ⟪f 2, u⟫ < 0) (k0 : ⟪g 0, u⟫ < 0) (k1 : 0 < ⟪g 1, u⟫) (k2 : 0 < ⟪g 2, u⟫)
    (hmu : 0 < ⟪m, u⟫) :
    (⟪x 2 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 5 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ ∧ ⟪x 5 - x 6, u⟫ ≤ ⟪x 4 - x 6, u⟫) ∨
      (⟪x 1 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫ ∧ ⟪x 1 - x 6, u⟫ ≤ ⟪x 5 - x 6, u⟫ ∧ ⟪x 4 - x 6, u⟫ ≤ ⟪x 5 - x 6, u⟫) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have := H.neg.facing_aux (u := -u) (m := -m) (by simp only [neg_sub', det_neg]; linarith) (neg_normal hm) (by rw [neg_sub', inner_neg_neg, nm]) (not_neg hN)
      (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
    simpa only [neg_sub', inner_neg_neg] using this
  · exact H.facing_aux hD hm nm hN h0 h0' h1 h2 k0 k1 k2 hmu

/-- If two heights and two weighted heights are in the same order, both heights are positive. -/
theorem heights_pos {A B J K z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 < z) (h : 0 < J + z * K) (h' : (K ≤ J ∧ B * J ≤ A * K) ∨ (J ≤ K ∧ A * K ≤ B * J)) : 0 < J ∧ 0 < K := by
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hJ : 0 < J := by
      by_contra! k
      linarith [mul_nonneg hz.le (neg_nonneg.2 (h1.trans k))]
    exact ⟨hJ, pos_of_mul_pos_right ((mul_pos hB hJ).trans_le h2) hA.le⟩
  · have hK : 0 < K := by
      by_contra! k
      linarith [mul_nonneg hz.le (neg_nonneg.2 k)]
    exact ⟨pos_of_mul_pos_right ((mul_pos hA hK).trans_le h2) hB.le, hK⟩

theorem ratio_le {J₁ K₁ J₂ K₂ s t p₁ q₁ p₂ q₂ : ℝ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂) (hs : 0 < s) (ht : 0 < t) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h : K₁ * J₂ * t ≤ K₂ * J₁ * s)
    (h1 : p₁ * J₁ ≤ q₁ * K₁) (h2 : q₂ * K₂ ≤ p₂ * J₂) : t * (p₁ * q₂) ≤ s * (p₂ * q₁) := by
  have a := mul_le_mul_of_nonneg_left h1 (mul_pos (mul_pos ht hq₂) hJ₂).le
  have b := mul_le_mul_of_nonneg_left h (mul_pos hq₁ hq₂).le
  have c := mul_le_mul_of_nonneg_left h2 (mul_pos (mul_pos hs hq₁) hJ₁).le
  exact le_of_mul_le_mul_right (by linarith : t * (p₁ * q₂) * (J₁ * J₂) ≤ s * (p₂ * q₁) * (J₁ * J₂)) (mul_pos hJ₁ hJ₂)

/-- The ratio of the two heights cannot stay between `1` and `B / A`. -/
theorem ratio_false {A B L N e s t : ℝ} (hA : 0 < A) (hB : 0 < B) (he : e ≤ 0) (hs : 0 < s) (h1 : s * B < t * A) (h2 : s * A < t * B)
    (p1 : 0 < (L + s * e) + s * (e + s * N)) (p2 : 0 < (L + t * e) + t * (e + t * N))
    (o1 : (e + s * N ≤ L + s * e ∧ B * (L + s * e) ≤ A * (e + s * N)) ∨ (L + s * e ≤ e + s * N ∧ A * (e + s * N) ≤ B * (L + s * e)))
    (o2 : (e + t * N ≤ L + t * e ∧ B * (L + t * e) ≤ A * (e + t * N)) ∨ (L + t * e ≤ e + t * N ∧ A * (e + t * N) ≤ B * (L + t * e))) : False := by
  have hst : s < t := by
    have : s * (A + B) < t * (A + B) := by linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have ht := hs.trans hst
  obtain ⟨J1, K1⟩ := heights_pos hA hB hs p1 o1
  obtain ⟨J2, K2⟩ := heights_pos hA hB ht p2 o2
  have hr : (e + s * N) * (L + t * e) * t ≤ (e + t * N) * (L + s * e) * s := by
    have a : 0 ≤ (t - s) * -e := mul_nonneg (sub_pos.2 hst).le (neg_nonneg.2 he)
    have b := mul_nonneg a J1.le
    have c := mul_nonneg (mul_pos K1 ht).le a
    linarith
  rcases o1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases o2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have := ratio_le J1 J2 hs ht hA one_pos hr a2 (p₂ := 1) (by linarith)
    linarith
  · have := ratio_le J1 J2 hs ht hA hA hr a2 b2
    linarith [mul_pos (sub_pos.2 hst) (mul_pos hB hA)]
  · have := ratio_le J1 J2 hs ht one_pos one_pos hr (p₁ := 1) (by linarith) (p₂ := 1) (by linarith)
    linarith
  · have := ratio_le J1 J2 hs ht one_pos hA hr (p₁ := 1) (by linarith) b2
    linarith

/-- **Two views with the same outline.** -/
theorem Solid.two_views (H : Solid x q t f g) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (h01 : 0 < ⟪g 0, x 1 - x 6⟫) (h21 : 0 < ⟪g 2, x 1 - x 6⟫) {r s h A B : ℝ} (hr : 0 < r)
    (hz : ∀ z, z = r ∨ z = s → ⟪f 1, x 1 - x 6⟫ + z < 0 ∧ 1 + z * ⟪f 2, x 2 - x 6⟫ < 0 ∧ ⟪g 0, x 1 - x 6⟫ + z * ⟪g 0, x 2 - x 6⟫ < 0 ∧ 0 < 1 + z * ⟪g 1, x 2 - x 6⟫ ∧ 0 < ⟪m, x 1 - x 6⟫ + z * ⟪m, x 2 - x 6⟫)
    (h0 : h * q 1 0 = q 2 0) (h1 : h ≤ 1) (eA : A = h * q 1 2 - q 2 2) (eB : B = q 2 1 - 1 + h * (1 - q 1 1)) (hA : 0 < A) (hB : 0 < B) (hAB : r * B < s * A) (hBA : r * A < s * B) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨⟨p00, -, -⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨⟨a1, a2, a3⟩, ⟨d0, d1, d2⟩, -⟩ := H.next
  obtain ⟨⟨e1, e2⟩, -⟩ := H.tip
  have hs : 0 < s := pos_of_mul_pos_left ((mul_pos hr hB).trans hAB) hA.le
  have hh : 0 < h := pos_of_mul_pos_left (h0 ▸ p20) p10.le
  have e := (H.cycle.tip_view (by
    change 1 < q 1 2 + q 1 0
    have : ⟪f 1, x 1 - x 6⟫ < 0 := by linarith [(hz r (.inl rfl)).1]
    linarith [mul_pos p11 (neg_pos.2 this)]) h21 h01 (not_cycle hN)).1
  change ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 at e
  have key : ∀ z, 0 < z → z = r ∨ z = s → 0 < (⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫) + z * (⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫) ∧
      ((⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫ ≤ ⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫ ∧
        B * (⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫) ≤ A * (⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫)) ∨
      (⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫ ≤ ⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫ ∧
        A * (⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫) ≤ B * (⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫))) := by
    intro z z0 hz'
    obtain ⟨z1, z2, z3, z4, z5⟩ := hz z hz'
    obtain ⟨u, hu⟩ : ∃ u, u = (0 : ℝ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + z • (x 2 - x 6) := ⟨_, rfl⟩
    have u1 : ⟪x 1 - x 6, u⟫ = ⟪x 1 - x 6, x 1 - x 6⟫ + z * ⟪x 1 - x 6, x 2 - x 6⟫ := by rw [hu, comb]; ring
    have u2 : ⟪x 2 - x 6, u⟫ = ⟪x 1 - x 6, x 2 - x 6⟫ + z * ⟪x 2 - x 6, x 2 - x 6⟫ := by rw [hu, comb, real_inner_comm (x 1 - x 6) (x 2 - x 6)]; ring
    have u4 : ⟪x 4 - x 6, u⟫ = q 1 0 * ⟪x 0 - x 6, u⟫ + q 1 1 * ⟪x 1 - x 6, u⟫ + q 1 2 * ⟪x 2 - x 6, u⟫ := by rw [H.a1, comb']
    have u5 : ⟪x 5 - x 6, u⟫ = q 2 0 * ⟪x 0 - x 6, u⟫ + q 2 1 * ⟪x 1 - x 6, u⟫ + q 2 2 * ⟪x 2 - x 6, u⟫ := by rw [H.a2, comb']
    have uu : ⟪u, u⟫ = ⟪x 1 - x 6, u⟫ + z * ⟪x 2 - x 6, u⟫ := by nth_rewrite 1 [hu]; rw [comb']; ring
    have f0 : 0 < ⟪f 0, u⟫ := by rw [hu, comb, H.nf0, a1]; linarith only [z0]
    have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
    have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
    have b21 := h21
    have F := H.facing hm nm hN (u := u) f0 (by rw [hu, comb, e1, e2]; ring) (by rw [hu, comb, H.nf1]; linarith only [z1])
      (by rw [hu, comb, a3]; linarith only [z2]) (by rw [hu, comb]; linarith only [z3])
      (by rw [hu, comb, H.ng1]; linarith only [z4]) (by rw [hu, comb, H.ng2]; linarith only [h21, z0])
        (by rw [hu, comb]; linarith only [z5])
    have W : ⟪x 5 - x 6, u⟫ - (h * ⟪x 4 - x 6, u⟫ + (1 - h) * ⟪x 1 - x 6, u⟫) = B * ⟪x 1 - x 6, u⟫ - A * ⟪x 2 - x 6, u⟫ := by
      rw [u4, u5, eA, eB]; linear_combination (-⟪x 0 - x 6, u⟫) * h0
    rw [← u1, ← u2, ← uu]
    refine ⟨U, ?_⟩
    rcases F with ⟨F1, F2, F3⟩ | ⟨F1, F2, F3⟩
    · exact .inl ⟨F1, by linarith only [W, mul_nonneg hh.le (sub_nonneg.2 F3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 F2)]⟩
    · exact .inr ⟨F1, by linarith only [W, mul_nonneg hh.le (sub_nonneg.2 F3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 F2)]⟩
  obtain ⟨p1, o1⟩ := key r hr (.inl rfl)
  obtain ⟨p2, o2⟩ := key s hs (.inr rfl)
  exact ratio_false hA hB e hr hAB hBA p1 p2 o1 o2

/-! ## The outline with five corners -/

theorem Solid.pentagon_aux' (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (e : ⟪m, x 0 - x 6⟫ = ⟪m, x 1 - x 6⟫) (e' : 0 < ⟪m, x 2 - x 6⟫) (hb : ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫) (hf : ⟪f 2, x 2 - x 6⟫ < 0) {u : ℝ³} (hu : u = (x 0 - x 6) - (x 1 - x 6))
    (h0 : 0 < ⟪x 0 - x 6, u⟫) (h2 : ⟪x 2 - x 6, u⟫ < 0) (h3 : ⟪x 3 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨a1, a2, a3⟩, -, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have b10 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  have b01 := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at h0; exact lt_irrefl _ h0
  obtain ⟨-, -, m1, -, -, -, -, m2⟩ := H.sides hD u (x 2 - x 6)
  obtain ⟨-, -, m4, m3⟩ := H.sides' hD u (x 2 - x 6)
  obtain ⟨-, m5⟩ := H.sides_top hD hm nm u (x 2 - x 6)
  have w : ∀ n : ℝ³, ⟪n, u⟫ = ⟪n, x 0 - x 6⟫ - ⟪n, x 1 - x 6⟫ := fun n => by rw [hu, inner_sub_right]
  refine rim5' (v := x 2 - x 6) H.injective hu0 3 2 6 0 5 (by decide) (m1 (.inl ?_) (.inl ?_)) (m2 (.inl ?_) (.inl ?_)) (m3 (.inl ?_) (.inr ⟨?_, ?_⟩)) (m4 (.inl ?_) (.inr ⟨?_, hf⟩))
    (m5 (.inr ⟨?_, e'⟩) (.inl ?_)) h3 (by rwa [sub_self, inner_zero_left]) (by rwa [sub_self, inner_zero_left])
  all_goals simp only [w, H.nf0, H.nt1, H.nt0, H.nt2, H.ng0, H.ng1, H.nf2, a3, e1, e3, e5, e6]; linarith only [hb, c0, b01, e, b10]

/-- **The outline `x 3`, `x 2`, `x 6`, `x 0`, `x 5`** next to the direction from `x 1` to `x 0`. -/
theorem Solid.pentagon' (H : Solid x q t f g) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (e : ⟪m, x 0 - x 6⟫ = ⟪m, x 1 - x 6⟫) (e' : 0 < ⟪m, x 2 - x 6⟫) (hb : ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫) (hf : ⟪f 2, x 2 - x 6⟫ < 0) {u : ℝ³} (hu : u = (x 0 - x 6) - (x 1 - x 6))
    (h0 : 0 < ⟪x 0 - x 6, u⟫) (h2 : ⟪x 2 - x 6, u⟫ < 0) (h3 : ⟪x 3 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (H.neg.pentagon_aux' (u := -u) (m := -m) (by simp only [neg_sub', det_neg]; linarith) (neg_normal hm) (by rw [neg_sub', inner_neg_neg, nm]) ?_ ?_ ?_ ?_
      (by rw [hu, neg_sub', neg_sub']; abel) ?_ ?_ ?_)
    all_goals simp only [neg_sub', inner_neg_neg]; assumption
  · exact H.pentagon_aux' hD hm nm e e' hb hf hu h0 h2 h3

/-! ## The faces in terms of the coordinates -/

/-- The solid with the vertices `p i`, `∑ j, q i j • p j` and `0`. -/
noncomputable def pts (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Fin 7 → ℝ³ := ![p 0, p 1, p 2, ∑ j, q 0 j • p j, ∑ j, q 1 j • p j, ∑ j, q 2 j • p j, 0]

variable {p : Fin 3 → ℝ³} {b : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ}

theorem image_pts (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Finset.univ.image (pts p q) = tipAndTwoTriangles p q := by
  ext y
  simp [pts, tipAndTwoTriangles, Fin.exists_fin_succ, eq_comm]
  tauto

theorem level {N : ℝ³} {s : Finset (Fin 7)} {l : ℝ} (h0 : (0 ∈ s ∧ ⟪N, p 0⟫ = l) ∨ (0 ∉ s ∧ ⟪N, p 0⟫ < l)) (h1 : (1 ∈ s ∧ ⟪N, p 1⟫ = l) ∨ (1 ∉ s ∧ ⟪N, p 1⟫ < l))
    (h2 : (2 ∈ s ∧ ⟪N, p 2⟫ = l) ∨ (2 ∉ s ∧ ⟪N, p 2⟫ < l))
    (h3 : (3 ∈ s ∧ q 0 0 * ⟪N, p 0⟫ + q 0 1 * ⟪N, p 1⟫ + q 0 2 * ⟪N, p 2⟫ = l) ∨ (3 ∉ s ∧ q 0 0 * ⟪N, p 0⟫ + q 0 1 * ⟪N, p 1⟫ + q 0 2 * ⟪N, p 2⟫ < l))
    (h4 : (4 ∈ s ∧ q 1 0 * ⟪N, p 0⟫ + q 1 1 * ⟪N, p 1⟫ + q 1 2 * ⟪N, p 2⟫ = l) ∨ (4 ∉ s ∧ q 1 0 * ⟪N, p 0⟫ + q 1 1 * ⟪N, p 1⟫ + q 1 2 * ⟪N, p 2⟫ < l))
    (h5 : (5 ∈ s ∧ q 2 0 * ⟪N, p 0⟫ + q 2 1 * ⟪N, p 1⟫ + q 2 2 * ⟪N, p 2⟫ = l) ∨ (5 ∉ s ∧ q 2 0 * ⟪N, p 0⟫ + q 2 1 * ⟪N, p 1⟫ + q 2 2 * ⟪N, p 2⟫ < l))
    (h6 : (6 ∈ s ∧ 0 = l) ∨ (6 ∉ s ∧ 0 < l)) : IsOuterNormal (pts p q) s N := by
  have k : ∀ i, ⟪N, ∑ j, q i j • p j⟫ = q i 0 * ⟪N, p 0⟫ + q i 1 * ⟪N, p 1⟫ + q i 2 * ⟪N, p 2⟫ := fun i => by rw [Fin.sum_univ_three, comb]
  have a : ∀ j, (j ∈ s ∧ ⟪N, pts p q j⟫ = l) ∨ (j ∉ s ∧ ⟪N, pts p q j⟫ < l) := by
    intro j; fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · change (_ ∧ ⟪N, ∑ j, q 0 j • p j⟫ = l) ∨ (_ ∧ ⟪N, ∑ j, q 0 j • p j⟫ < l); rw [k]; exact h3
    · change (_ ∧ ⟪N, ∑ j, q 1 j • p j⟫ = l) ∨ (_ ∧ ⟪N, ∑ j, q 1 j • p j⟫ < l); rw [k]; exact h4
    · change (_ ∧ ⟪N, ∑ j, q 2 j • p j⟫ = l) ∨ (_ ∧ ⟪N, ∑ j, q 2 j • p j⟫ < l); rw [k]; exact h5
    · change (_ ∧ ⟪N, (0 : ℝ³)⟫ = l) ∨ (_ ∧ ⟪N, (0 : ℝ³)⟫ < l); rw [inner_zero_right]; exact h6
  intro i hi j
  have ei : ⟪N, pts p q i⟫ = l := by
    rcases a i with h | h
    · exact h.2
    · exact absurd hi h.1
  rcases a j with h | h
  · exact ⟨fun _ => h.2.trans ei.symm, fun k => absurd h.1 k⟩
  · exact ⟨fun k => absurd k h.1, fun _ => h.2.trans_eq ei.symm⟩

theorem exists_vec (hD : det3 (p 0) (p 1) (p 2) ≠ 0) (α β γ : ℝ) : ∃ N : ℝ³, ⟪N, p 0⟫ = α ∧ ⟪N, p 1⟫ = β ∧ ⟪N, p 2⟫ = γ := by
  rw [det_eq] at hD
  obtain ⟨e, f, g, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, -⟩ := Minimality.TricappedInterval.exists_dual hD
  refine ⟨α • e + β • f + γ • g, ?_, ?_, ?_⟩ <;> rw [comb']
  · rw [h1, h4, h7]; ring
  · rw [h2, h5, h8]; ring
  · rw [h3, h6, h9]; ring

/-- The nine faces in terms of the coordinates. The plane of `p j`, `p k`, `A i` is `∑ l, v l - v i / c i = 1`, and the plane of `p i`, `A j`, `A k` is `∑ l, b i l * v l = 1`. -/
structure Shape (q b : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop where
  pos : ∀ i j, 0 < q i j
  c_pos : ∀ i, 0 < c i
  diag : ∀ i, c i * (∑ j, q i j - 1) = q i i
  off : ∀ i l, i ≠ l → c i * (∑ j, q l j - 1) < q l i
  one : ∀ i, b i i = 1
  face : ∀ i l, i ≠ l → b i l < 1 ∧ ∑ m, b i m * q l m = 1
  below : ∀ i, ∑ m, b i m * q i m < 1

theorem div_eq {R y c : ℝ} (hc : 0 < c) (h : c * R = y) : y * (1 - 1 / c) = y - R := by rw [← h]; field_simp

theorem div_less {R y c : ℝ} (hc : 0 < c) (h : c * R < y) : y * (1 - 1 / c) < y - R := by
  have : R < y / c := by rw [lt_div_iff₀ hc]; linarith
  have e : y * (1 - 1 / c) = y - y / c := by ring
  linarith

theorem Shape.solid (S : Shape q b c) (hD : det3 (p 0) (p 1) (p 2) ≠ 0) :
    ∃ t f g, Solid (pts p q) q t f g ∧ (∀ i j, ⟪g i, p j⟫ = b i j) ∧ ∀ i, ⟪f i, p i⟫ = 1 - 1 / c i := by
  obtain ⟨t0, a00, a01, a02⟩ := exists_vec hD (-1) 0 0
  obtain ⟨t1, a10, a11, a12⟩ := exists_vec hD 0 (-1) 0
  obtain ⟨t2, a20, a21, a22⟩ := exists_vec hD 0 0 (-1)
  obtain ⟨f0, b00, b01, b02⟩ := exists_vec hD (1 - 1 / c 0) 1 1
  obtain ⟨f1, b10, b11, b12⟩ := exists_vec hD 1 (1 - 1 / c 1) 1
  obtain ⟨f2, b20, b21, b22⟩ := exists_vec hD 1 1 (1 - 1 / c 2)
  obtain ⟨g0, c00, c01, c02⟩ := exists_vec hD 1 (b 0 1) (b 0 2)
  obtain ⟨g1, c10, c11, c12⟩ := exists_vec hD (b 1 0) 1 (b 1 2)
  obtain ⟨g2, c20, c21, c22⟩ := exists_vec hD (b 2 0) (b 2 1) 1
  obtain ⟨P, cp, dg, of, on, fa, be⟩ := S
  have x6 : pts p q 6 = 0 := rfl
  have P00 := P 0 0; have P01 := P 0 1; have P02 := P 0 2
  have P10 := P 1 0; have P11 := P 1 1; have P12 := P 1 2
  have P20 := P 2 0; have P21 := P 2 1; have P22 := P 2 2
  have i0 := one_div_pos.2 (cp 0)
  have i1 := one_div_pos.2 (cp 1)
  have i2 := one_div_pos.2 (cp 2)
  have k0 := div_eq (cp 0) (dg 0)
  have k1 := div_eq (cp 1) (dg 1)
  have k2 := div_eq (cp 2) (dg 2)
  have k01 := div_less (cp 0) (of 0 1 (by decide))
  have k02 := div_less (cp 0) (of 0 2 (by decide))
  have k10 := div_less (cp 1) (of 1 0 (by decide))
  have k12 := div_less (cp 1) (of 1 2 (by decide))
  have k20 := div_less (cp 2) (of 2 0 (by decide))
  have k21 := div_less (cp 2) (of 2 1 (by decide))
  obtain ⟨m01, n01⟩ := fa 0 1 (by decide)
  obtain ⟨m02, n02⟩ := fa 0 2 (by decide)
  obtain ⟨m10, n10⟩ := fa 1 0 (by decide)
  obtain ⟨m12, n12⟩ := fa 1 2 (by decide)
  obtain ⟨m20, n20⟩ := fa 2 0 (by decide)
  obtain ⟨m21, n21⟩ := fa 2 1 (by decide)
  have l0 := be 0; have l1 := be 1; have l2 := be 2
  rw [Fin.sum_univ_three] at k0 k1 k2 k01 k02 k10 k12 k20 k21 n01 n02 n10 n12 n20 n21 l0 l1 l2
  simp only [on] at n01 n02 n10 n12 n20 n21 l0 l1 l2
  refine ⟨![t0, t1, t2], ![f0, f1, f2], ![g0, g1, g2], ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change IsOuterNormal _ _ t0
    refine level (l := 0) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, rfl⟩) <;>
      simp only [a00, a01, a02] <;> linarith only [P00, P10, P20]
  · change IsOuterNormal _ _ t1
    refine level (l := 0) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, rfl⟩) <;>
      simp only [a10, a11, a12] <;> linarith only [P01, P11, P21]
  · change IsOuterNormal _ _ t2
    refine level (l := 0) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, rfl⟩) <;>
      simp only [a20, a21, a22] <;> linarith only [P02, P12, P22]
  · change IsOuterNormal _ _ f0
    refine level (l := 1) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [b00, b01, b02] <;> linarith only [i0, k0, k01, k02]
  · change IsOuterNormal _ _ f1
    refine level (l := 1) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [b10, b11, b12] <;> linarith only [i1, k10, k1, k12]
  · change IsOuterNormal _ _ f2
    refine level (l := 1) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [b20, b21, b22] <;> linarith only [i2, k20, k21, k2]
  · rw [x6, sub_zero]; exact a00
  · rw [x6, sub_zero]; exact a11
  · rw [x6, sub_zero]; exact a22
  · rw [x6, sub_zero]; exact b01
  · rw [x6, sub_zero]; exact b12
  · rw [x6, sub_zero]; exact b20
  · simp only [x6, sub_zero]; exact Fin.sum_univ_three fun j => q 0 j • p j
  · simp only [x6, sub_zero]; exact Fin.sum_univ_three fun j => q 1 j • p j
  · simp only [x6, sub_zero]; exact Fin.sum_univ_three fun j => q 2 j • p j
  · change IsOuterNormal _ _ g0
    refine level (l := 1) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [c00, c01, c02] <;> linarith
  · change IsOuterNormal _ _ g1
    refine level (l := 1) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [c10, c11, c12] <;> linarith
  · change IsOuterNormal _ _ g2
    refine level (l := 1) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [c20, c21, c22] <;> linarith
  · rw [x6, sub_zero]; exact c00
  · rw [x6, sub_zero]; exact c11
  · rw [x6, sub_zero]; exact c22
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [c00.trans (on 0).symm, c01, c02, c10, c11.trans (on 1).symm, c12, c20, c21, c22.trans (on 2).symm]
  · intro i
    fin_cases i
    exacts [b00, b11, b22]

/-- The face `A 0`, `A 1`, `A 2`. -/
theorem exists_top (hD : det3 (p 0) (p 1) (p 2) ≠ 0) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) : ∃ m, IsOuterNormal (pts p q) {3, 4, 5} m ∧ ⟪m, pts p q 3 - pts p q 6⟫ = 1 ∧ ∀ i, ⟪m, p i⟫ = h i := by
  obtain ⟨m, m0, m1, m2⟩ := exists_vec hD (h 0) (h 1) (h 2)
  obtain ⟨h0, k0⟩ := hh 0
  obtain ⟨h1, k1⟩ := hh 1
  obtain ⟨h2, k2⟩ := hh 2
  rw [Fin.sum_univ_three] at k0 k1 k2
  refine ⟨m, ?_, ?_, fun i => ?_⟩
  · refine level (l := 1) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inr ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inl ⟨by decide, ?_⟩) (.inr ⟨by decide, one_pos⟩) <;>
      simp only [m0, m1, m2] <;> linarith
  · rw [show pts p q 6 = 0 from rfl, sub_zero]
    change ⟪m, ∑ j, q 0 j • p j⟫ = 1
    rw [Fin.sum_univ_three, comb, m0, m1, m2]; linarith
  · fin_cases i
    exacts [m0, m1, m2]

/-! ## All orders of the three indices -/

theorem Shape.perm (S : Shape q b c) (π : Equiv.Perm (Fin 3)) : Shape (fun i j => q (π i) (π j)) (fun i j => b (π i) (π j)) (c ∘ π) where
  pos i j := S.pos _ _
  c_pos i := S.c_pos _
  diag i := by rw [Equiv.sum_comp π fun j => q (π i) j]; exact S.diag _
  off i l h := by rw [Equiv.sum_comp π fun j => q (π l) j]; exact S.off _ _ (π.injective.ne h)
  one i := S.one _
  face i l h := by rw [Equiv.sum_comp π fun j => b (π i) j * q (π l) j]; exact S.face _ _ (π.injective.ne h)
  below i := by rw [Equiv.sum_comp π fun j => b (π i) j * q (π i) j]; exact S.below _

theorem points_perm (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) : tipAndTwoTriangles (p ∘ π) (fun i j => q (π i) (π j)) = tipAndTwoTriangles p q := by
  have e : ∀ r : Fin 3 → ℝ³, ({0, r 0, r 1, r 2} : Finset ℝ³) = insert 0 (Finset.univ.image r) := fun r => by
    ext y; simp [Fin.exists_fin_succ, eq_comm]
  have e2 : (fun i => ∑ j, q (π i) (π j) • (p ∘ π) j) = (fun i => ∑ j, q i j • p j) ∘ π := by
    ext1 i; exact Equiv.sum_comp π fun j => q (π i) j • p j
  rw [tipAndTwoTriangles, tipAndTwoTriangles, e2, e, e, ← Finset.image_image, ← Finset.image_image, Finset.image_univ_of_surjective π.surjective]

theorem exists_perm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j ∧ π 2 = k := by
  revert i j k; decide

/-- **Two views with the same outline**, in terms of the coordinates. -/
theorem Shape.two_views (S : Shape q b c) (hp : LinearIndependent ℝ p) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (b1 : 0 < b i j) (b2 : 0 < b k j) {r s l A B : ℝ} (hr : 0 < r)
    (hz : ∀ z, z = r ∨ z = s → c j * (1 + z) < 1 ∧ c k * (1 + z) < z ∧ b i j + z * b i k < 0 ∧ 0 < 1 + z * b j k ∧ 0 < h j + z * h k)
    (h0 : l * q j i = q k i) (h1 : l ≤ 1) (eA : A = l * q j k - q k k) (eB : B = q k j - 1 + l * (1 - q j j)) (hA : 0 < A) (hB : 0 < B) (hAB : r * B < s * A) (hBA : r * A < s * B) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  rw [← points_perm p q π, ← image_pts]
  have hD : det3 ((p ∘ π) 0) ((p ∘ π) 1) ((p ∘ π) 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct (hp.comp _ π.injective) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨t, f, g, H, hg, hf⟩ := (S.perm π).solid hD
  obtain ⟨m, hm, nm, vm⟩ := exists_top (h := h ∘ π) hD (q := fun i j => q (π i) (π j)) fun i => ⟨(hh _).1, by rw [← (hh (π i)).2]; exact Equiv.sum_comp π fun j => h j * q (π i) j⟩
  have e : ∀ (N : ℝ³) (i : Fin 3), ⟪N, pts (p ∘ π) (fun i j => q (π i) (π j)) (![0, 1, 2] i) - pts (p ∘ π) (fun i j => q (π i) (π j)) 6⟫ = ⟪N, (p ∘ π) i⟫ := fun N i => by
    rw [show pts (p ∘ π) (fun i j => q (π i) (π j)) 6 = 0 from rfl, sub_zero]; fin_cases i <;> rfl
  have e1 := fun N => e N 1
  have e2 := fun N => e N 2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at e1 e2
  refine H.two_views hm nm (by rw [e1, hg]; exact b1) (by rw [e1, hg]; exact b2) hr (fun z hz' => ?_) h0 h1 eA eB hA hB hAB hBA
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz z hz'
  simp only [e1, e2, hg, hf, vm]
  have j1 : 1 + z < 1 / c (π 1) := by rw [lt_div_iff₀ (S.c_pos _)]; linarith
  have j2 : 1 + z < z / c (π 2) := by rw [lt_div_iff₀ (S.c_pos _)]; linarith
  have j3 : z * (1 - 1 / c (π 2)) = z - z / c (π 2) := by ring
  refine ⟨?_, ?_, z3, z4, z5⟩
  · change 1 - 1 / c (π 1) + z < 0; linarith only [j1]
  · change 1 + z * (1 - 1 / c (π 2)) < 0; linarith

/-! ## A cyclic second triangle -/

/-- The coordinates of a second triangle with a cyclic matrix. -/
def cyc (d a b : ℝ) : Fin 3 → Fin 3 → ℝ := ![![d, a, b], ![b, d, a], ![a, b, d]]

/-- The faces of the solid with a cyclic matrix. Here `a + b = 1 + 2 * d` means that the three piercing numbers are `1 / 3`. -/
theorem cyc_shape {d a b : ℝ} (hd : 0 < d) (ha : d < a) (hb : d < b) (hs : a + b = 1 + 2 * d) :
    ∃ m n : ℝ, Shape (cyc d a b) (cyc 1 m n) (fun _ => 1 / 3) ∧ (a < b → n < m) := by
  have hΔ : 0 < a * b - d ^ 2 := by nlinarith only [hd, ha, hb, mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
  obtain ⟨m, hm⟩ : ∃ m, m = (a * (1 - a) - d * (1 - b)) / (a * b - d ^ 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b * (1 - b) - d * (1 - a)) / (a * b - d ^ 2) := ⟨_, rfl⟩
  have hm' : m * (a * b - d ^ 2) = a * (1 - a) - d * (1 - b) := by rw [hm, div_mul_cancel₀ _ hΔ.ne']
  have hn' : n * (a * b - d ^ 2) = b * (1 - b) - d * (1 - a) := by rw [hn, div_mul_cancel₀ _ hΔ.ne']
  have e1 : b + d * m + a * n = 1 := mul_right_cancel₀ hΔ.ne' (by linear_combination d * hm' + a * hn')
  have e2 : a + b * m + d * n = 1 := mul_right_cancel₀ hΔ.ne' (by linear_combination b * hm' + d * hn')
  have m1 : m < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    rw [hm']
    nlinarith only [ha, hs, mul_pos (sub_pos.2 ha) hd]
  have n1 : n < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    rw [hn']
    nlinarith only [hb, hs, mul_pos (sub_pos.2 hb) hd]
  have e3 : d + a * m + b * n < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    have : (d + a * m + b * n) * (a * b - d ^ 2) = d * (a * b - d ^ 2) + a * (a * (1 - a) - d * (1 - b)) + b * (b * (1 - b) - d * (1 - a)) := by linear_combination a * hm' + b * hn'
    rw [this]
    obtain rfl : b = 1 + 2 * d - a := by linarith only [hs]
    nlinarith [sq_nonneg (2 * a - 1 - 2 * d), mul_nonneg hd.le (sq_nonneg (2 * a - 1 - 2 * d)), mul_pos hd hd]
  refine ⟨m, n, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hab => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [cyc] <;> linarith only [hd, ha, hb]
  · intro i; norm_num
  · intro i; fin_cases i <;> simp [cyc, Fin.sum_univ_three] <;> linarith only [hs]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [cyc, Fin.sum_univ_three]; linarith)
  · intro i; fin_cases i <;> simp [cyc]
  · intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp only [cyc, Fin.sum_univ_three]; refine ⟨?_, ?_⟩ <;> simp <;> linarith)
  · intro i; fin_cases i <;> simp [cyc, Fin.sum_univ_three] <;> linarith only [e3]
  · refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    rw [hm', hn']
    nlinarith only [ha, hb, hs, mul_pos (sub_pos.2 hab) hd]

/-- A face in the form of `ThirdTurnMirrors.lean`. -/
theorem face_of_normal {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) (hs : s.Nonempty) : SymmetricTricapped.Face x s := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨(innerₛₗ ℝ m).toAffineMap + AffineMap.const ℝ ℝ³ (-⟪m, x i⟫), fun j => ?_⟩
  change (_ → ⟪m, x j⟫ + -⟪m, x i⟫ = 0) ∧ (_ → ⟪m, x j⟫ + -⟪m, x i⟫ < 0)
  exact ⟨fun hj => by rw [(h i hi j).1 hj]; ring, fun hj => by linarith [(h i hi j).2 hj]⟩

/-- The three products of the edges at the tip are in cyclic order, so they are equal. This is one of the three steps. -/
theorem cyc_step {d a b m n : ℝ} (hab : a < b) (h2 : b + d ≤ 2 * a) (hmn : n < m) (H : Solid x (cyc d a b) t f g)
    (hg : ⟪g 2, x 0 - x 6⟫ = m ∧ ⟪g 2, x 1 - x 6⟫ = n) (hf : ⟪f 2, x 2 - x 6⟫ < 0) {w : ℝ³} (hw : IsOuterNormal x {3, 4, 5} w) (nw : ⟪w, x 3 - x 6⟫ = 1)
    (e : ⟪w, x 0 - x 6⟫ = ⟪w, x 1 - x 6⟫) (e' : 0 < ⟪w, x 2 - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {S : ℝ}
    (s0 : ⟪x 0 - x 6, x 0 - x 6⟫ + ⟪x 0 - x 6, x 1 - x 6⟫ + ⟪x 0 - x 6, x 2 - x 6⟫ = S) (s1 : ⟪x 0 - x 6, x 1 - x 6⟫ + ⟪x 1 - x 6, x 1 - x 6⟫ + ⟪x 1 - x 6, x 2 - x 6⟫ = S) :
    ⟪x 1 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 2 - x 6⟫ := by
  by_contra! k
  have a0 : x 3 - x 6 = d • (x 0 - x 6) + a • (x 1 - x 6) + b • (x 2 - x 6) := H.a0
  have a2 : x 5 - x 6 = a • (x 0 - x 6) + b • (x 1 - x 6) + d • (x 2 - x 6) := H.a2
  have hinj := H.injective
  have hne : (x 0 - x 6) - (x 1 - x 6) ≠ 0 := fun h => by
    have : x 0 = x 1 := by rw [← sub_eq_zero, ← h]; abel
    exact absurd (hinj this) (by decide)
  have L := real_inner_self_pos.2 hne
  obtain ⟨u, hu⟩ : ∃ u, u = (x 0 - x 6) - (x 1 - x 6) := ⟨_, rfl⟩
  have u0 : ⟪x 0 - x 6, u⟫ = ⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ := by rw [hu, inner_sub_right]
  have u1 : ⟪x 1 - x 6, u⟫ = ⟪x 0 - x 6, x 1 - x 6⟫ - ⟪x 1 - x 6, x 1 - x 6⟫ := by rw [hu, inner_sub_right, real_inner_comm (x 0 - x 6) (x 1 - x 6)]
  have u2 : ⟪x 2 - x 6, u⟫ = ⟪x 0 - x 6, x 2 - x 6⟫ - ⟪x 1 - x 6, x 2 - x 6⟫ := by rw [hu, inner_sub_right, real_inner_comm (x 0 - x 6) (x 2 - x 6), real_inner_comm (x 1 - x 6) (x 2 - x 6)]
  rw [← hu] at L
  nth_rewrite 1 [hu] at L
  rw [inner_sub_left] at L
  have r : ⟪x 0 - x 6, u⟫ + ⟪x 1 - x 6, u⟫ + ⟪x 2 - x 6, u⟫ = 0 := by linarith only [s0, s1, u0, u1, u2]
  have u2' : ⟪x 2 - x 6, u⟫ < 0 := by linarith
  refine hN (H.pentagon' hw nw e e' (by rw [hg.1, hg.2]; exact hmn) hf hu (by linarith) u2' ?_)
  rw [a0, a2, comb', comb']
  generalize ⟪x 0 - x 6, u⟫ = I at *
  generalize ⟪x 1 - x 6, u⟫ = J at *
  generalize ⟪x 2 - x 6, u⟫ = K at *
  obtain rfl : J = -I - K := by linarith
  -- twice the first number is larger than the second
  have j1 : 0 < 2 * I + K := by linarith
  have j2 := mul_nonneg (sub_nonneg.2 h2) j1.le
  have j3 := mul_pos (sub_pos.2 hab) (neg_pos.2 u2')
  have j4 := mul_pos (sub_pos.2 hab) j1
  nlinarith only [h2, k, u2, j2, j3]

theorem cyclic_aux {d a b : ℝ} (hp : LinearIndependent ℝ p) (hd : 0 < d) (hs : a + b = 1 + 2 * d) (hab : a < b) (ha : d + 1 / 3 ≤ a) : IsLocallyRupert (tipAndTwoTriangles p (cyc d a b)) := by
  obtain ⟨m, n, S, hmn⟩ := cyc_shape hd (by linarith) (by linarith) hs
  replace hmn := hmn hab
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨t, f, g, H, hg, hf⟩ := S.solid hD
  have h0 : (0 : ℝ) < 1 / (1 + 3 * d) := by positivity
  obtain ⟨w, hw, nw, vw⟩ := exists_top (h := fun _ => 1 / (1 + 3 * d)) (q :=
    cyc d a b) hD fun i => ⟨by rw [div_lt_one (by linarith only [hd])]; linarith, by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div, div_eq_one_iff_eq (by linarith)]
    fin_cases i <;> simp [cyc, Fin.sum_univ_three] <;> linarith only [hs]⟩
  rw [← image_pts]
  by_contra hN
  have x6 : pts p (cyc d a b) 6 = 0 := rfl
  have x0 : pts p (cyc d a b) 0 - pts p (cyc d a b) 6 = p 0 := sub_zero _
  have x1 : pts p (cyc d a b) 1 - pts p (cyc d a b) 6 = p 1 := sub_zero _
  have x2 : pts p (cyc d a b) 2 - pts p (cyc d a b) 6 = p 2 := sub_zero _
  obtain ⟨q1, q2⟩ := H.equal_heights hN (c := fun _ => 1 / 3) (fun i => by
    have := S.diag i
    rwa [Fin.sum_univ_three] at this) (by norm_num) rfl
  simp only [x0, x1, x2, comb] at q1 q2
  have c10 := real_inner_comm (p 0) (p 1)
  have c20 := real_inner_comm (p 0) (p 2)
  have c21 := real_inner_comm (p 1) (p 2)
  have f2 : ∀ i, ⟪f i, p i⟫ < 0 := fun i => by rw [hf]; norm_num
  have w4 : ⟪w, pts p (cyc d a b) 4 - pts p (cyc d a b) 6⟫ = 1 := (same hw (i := 3) (by decide) (by decide)).trans nw
  have w5 : ⟪w, pts p (cyc d a b) 5 - pts p (cyc d a b) 6⟫ = 1 := (same hw (i := 3) (by decide) (by decide)).trans nw
  have cq : (fun i j => cyc d a b (![1, 2, 0] i) (![1, 2, 0] j)) = cyc d a b := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have H1 := H.cycle
  rw [cq] at H1
  have H2 := H1.cycle
  rw [cq] at H2
  have hw1 : IsOuterNormal (pts p (cyc d a b) ∘ ![1, 2, 0, 4, 5, 3, 6]) {3, 4, 5} w := relabel hw _ (by decide)
  have hw2 : IsOuterNormal ((pts p (cyc d a b) ∘ ![1, 2, 0, 4, 5, 3, 6]) ∘ ![1, 2, 0, 4, 5, 3, 6]) {3, 4, 5} w := relabel hw1 _ (by decide)
  have k0 : ⟪p 1, p 2⟫ ≤ ⟪p 0, p 2⟫ := by
    have := cyc_step hab (by linarith only [hs, ha]) hmn H (by rw [x0, x1, hg, hg]; exact ⟨rfl, rfl⟩)
      (by rw [x2]; exact f2 2) hw nw (by rw [x0, x1, vw, vw]) (by rw [x2, vw]; exact h0) hN
      (S := ⟪p 0, p 0⟫ + ⟪p 0, p 1⟫ + ⟪p 0, p 2⟫) (by rw [x0, x1, x2]) (by rw [x0, x1, x2]; linarith only [q1, c10])
    rwa [x0, x1, x2] at this
  have k1 : ⟪p 2, p 0⟫ ≤ ⟪p 1, p 0⟫ := by
    have := cyc_step hab (by linarith only [hs, ha]) hmn H1 (m := m) (n := n)
      (by change ⟪g 0, pts p (cyc d a b) 1 - pts p (cyc d a b) 6⟫ = m ∧ ⟪g 0, pts p (cyc d a b) 2 - pts p (cyc d a b) 6⟫ = n; rw [x1, x2, hg, hg]; exact ⟨rfl, rfl⟩)
      (by change ⟪f 0, pts p (cyc d a b) 0 - pts p (cyc d a b) 6⟫ < 0; rw [x0]; exact f2 0) hw1 w4
      (by change ⟪w, pts p (cyc d a b) 1 - pts p (cyc d a b) 6⟫ = ⟪w, pts p (cyc d a b) 2 - pts p (cyc d a b) 6⟫; rw [x1, x2, vw, vw])
      (by change 0 < ⟪w, pts p (cyc d a b) 0 - pts p (cyc d a b) 6⟫; rw [x0, vw]; exact h0) (not_cycle hN)
      (S := ⟪p 1, p 1⟫ + ⟪p 1, p 2⟫ + ⟪p 1, p 0⟫) (by
        change ⟪p 1 - 0, p 1 - 0⟫ + ⟪p 1 - 0, p 2 - 0⟫ + ⟪p 1 - 0, p 0 - 0⟫ = _
        simp only [sub_zero]) (by
        change ⟪p 1 - 0, p 2 - 0⟫ + ⟪p 2 - 0, p 2 - 0⟫ + ⟪p 2 - 0, p 0 - 0⟫ = _
        simp only [sub_zero]; linarith only [q2, c21])
    change ⟪p 2 - 0, p 0 - 0⟫ ≤ ⟪p 1 - 0, p 0 - 0⟫ at this
    simpa only [sub_zero] using this
  have k2 : ⟪p 0, p 1⟫ ≤ ⟪p 2, p 1⟫ := by
    have := cyc_step hab (by linarith only [hs, ha]) hmn H2 (m := m) (n := n)
      (by change ⟪g 1, pts p (cyc d a b) 2 - pts p (cyc d a b) 6⟫ = m ∧ ⟪g 1, pts p (cyc d a b) 0 - pts p (cyc d a b) 6⟫ = n; rw [x0, x2, hg, hg]; exact ⟨rfl, rfl⟩)
      (by change ⟪f 1, pts p (cyc d a b) 1 - pts p (cyc d a b) 6⟫ < 0; rw [x1]; exact f2 1) hw2 w5
      (by change ⟪w, pts p (cyc d a b) 2 - pts p (cyc d a b) 6⟫ = ⟪w, pts p (cyc d a b) 0 - pts p (cyc d a b) 6⟫; rw [x0, x2, vw, vw])
      (by change 0 < ⟪w, pts p (cyc d a b) 1 - pts p (cyc d a b) 6⟫; rw [x1, vw]; exact h0) (not_cycle (not_cycle hN))
      (S := ⟪p 2, p 2⟫ + ⟪p 2, p 0⟫ + ⟪p 2, p 1⟫) (by
        change ⟪p 2 - 0, p 2 - 0⟫ + ⟪p 2 - 0, p 0 - 0⟫ + ⟪p 2 - 0, p 1 - 0⟫ = _
        simp only [sub_zero]) (by
        change ⟪p 2 - 0, p 0 - 0⟫ + ⟪p 0 - 0, p 0 - 0⟫ + ⟪p 0 - 0, p 1 - 0⟫ = _
        simp only [sub_zero]; linarith only [q1, q2, c20])
    change ⟪p 0 - 0, p 1 - 0⟫ ≤ ⟪p 2 - 0, p 1 - 0⟫ at this
    simpa only [sub_zero] using this
  -- the third of a turn
  obtain ⟨L, hL⟩ := NearSept.Domain.exists_isometry_of_inner (u := fun i => p (i + 1)) (v := p) (fun i j => by
    fin_cases i <;> fin_cases j
    · change ⟪p 1, p 1⟫ = ⟪p 0, p 0⟫; linarith only [q1, c10, c20, c21, k0, k1, k2]
    · change ⟪p 1, p 2⟫ = ⟪p 0, p 1⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 1, p 0⟫ = ⟪p 0, p 2⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 2, p 1⟫ = ⟪p 1, p 0⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 2, p 2⟫ = ⟪p 1, p 1⟫; linarith only [q2, c10, c20, c21, k0, k1, k2]
    · change ⟪p 2, p 0⟫ = ⟪p 1, p 2⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 0, p 1⟫ = ⟪p 2, p 0⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 0, p 2⟫ = ⟪p 2, p 1⟫; linarith only [c10, c20, c21, k0, k1, k2]
    · change ⟪p 0, p 0⟫ = ⟪p 2, p 2⟫; linarith) (by rw [← det_eq]; exact hD)
  have L0 : L (p 0) = p 1 := (hL 0).symm
  have L1 : L (p 1) = p 2 := (hL 1).symm
  have L2 : L (p 2) = p 0 := (hL 2).symm
  have F : ∀ s ∈ SevenVertexSymmetries.ofs, SymmetricTricapped.Face (pts p (cyc d a b)) s := by
    intro s hs'
    simp only [SevenVertexSymmetries.ofs, List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [face_of_normal H.t2 (by decide), face_of_normal H.t0 (by decide), face_of_normal H.t1 (by decide), face_of_normal H.f2 (by decide), face_of_normal H.f0 (by decide),
      face_of_normal H.f1 (by decide), face_of_normal H.g0 (by decide), face_of_normal H.g1 (by decide), face_of_normal H.g2 (by decide), face_of_normal hw (by decide)]
  obtain ⟨G, G6, hG⟩ := ThirdTurnMirrors.symmetry_of_turn F hN (G := L.toLinearIsometry.toAffineIsometry) (by change L 0 = 0; exact map_zero L) (fun i => by
    fin_cases i
    · refine ⟨L0, ?_⟩
      change L (∑ j, cyc d a b 0 j • p j) = ∑ j, cyc d a b 1 j • p j
      simp only [Fin.sum_univ_three, map_add, map_smul, L0, L1, L2]; change d • p 1 + a • p 2 + b • p 0 = b • p 0 + d • p 1 + a • p 2; abel
    · refine ⟨L1, ?_⟩
      change L (∑ j, cyc d a b 1 j • p j) = ∑ j, cyc d a b 2 j • p j
      simp only [Fin.sum_univ_three, map_add, map_smul, L0, L1, L2]; change b • p 1 + d • p 2 + a • p 0 = a • p 0 + b • p 1 + d • p 2; abel
    · refine ⟨L2, ?_⟩
      change L (∑ j, cyc d a b 2 j • p j) = ∑ j, cyc d a b 0 j • p j
      simp only [Fin.sum_univ_three, map_add, map_smul, L0, L1, L2]; change a • p 1 + b • p 2 + d • p 0 = d • p 0 + a • p 1 + b • p 2; abel) (Equiv.swap 1 2)
  -- the mirror that exchanges `p 1` and `p 2`
  have G0 : G 0 = 0 := G6
  have lin : ∀ y, G.linearIsometryEquiv y = G y := fun y => by
    have := G.map_vsub y 0
    rw [G0] at this
    simpa using this
  have g0 : G (p 0) = p 0 := (hG 0).1
  have g1 : G (p 1) = p 2 := (hG 1).1
  have g2 : G (p 2) = p 1 := (hG 2).1
  have g3 : G (∑ j, cyc d a b 0 j • p j) = ∑ j, cyc d a b 0 j • p j := (hG 0).2
  rw [Fin.sum_univ_three, ← lin] at g3
  rw [map_add, map_add, map_smul, map_smul, map_smul, lin, lin, lin, g0, g1, g2] at g3
  change d • p 0 + a • p 2 + b • p 1 = d • p 0 + a • p 1 + b • p 2 at g3
  have g4 : (b - a) • (p 1 - p 2) = 0 := by
    rw [show (b - a) • (p 1 - p 2) = (d • p 0 + a • p 2 + b • p 1) - (d • p 0 + a • p 1 + b • p 2) by module, g3, sub_self]
  rcases smul_eq_zero.1 g4 with h | h
  · linarith only [hab, h]
  · exact absurd (hp.injective (sub_eq_zero.1 h)) (by decide)

/-- **A cyclic second triangle.** -/
theorem cyclic {d a b : ℝ} (hp : LinearIndependent ℝ p) (hd : 0 < d) (hs : a + b = 1 + 2 * d) (hab : a ≠ b) (ha : d + 1 / 3 ≤ a) (hb : d + 1 / 3 ≤ b) :
    IsLocallyRupert (tipAndTwoTriangles p (cyc d a b)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact cyclic_aux hp hd hs h ha
  · rw [← points_perm p _ (Equiv.swap 1 2)]
    have e : (fun i j => cyc d a b (Equiv.swap 1 2 i) (Equiv.swap 1 2 j)) = cyc d b a := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact cyclic_aux (hp.comp _ (Equiv.injective _)) hd (by linarith only [hs]) h hb

end MinimalityExtra.TipPiercing
