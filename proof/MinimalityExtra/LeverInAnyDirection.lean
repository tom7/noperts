module

public import MinimalityExtra
public import MinimalityExtra.ReciprocalViews

/-!
# A lever in any direction

Proof of `LeverInAnyDirectionIsLocallyRupert`.

- `RisesInView.neg`: From the other side, the other diagonal is in front.
- `exists_cross`: The diagonals of a quadrilateral outline cross.
- `leverAlongAnEdge_of_anyDirection`, `reciprocalViews_of_anyDirection`: It contains two older statements.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

open LeverPentagon (S Ccw ccw_or S_neg locallyRupert_of_outline)

theorem leverInAnyDirectionIsLocallyRupert : LeverInAnyDirectionIsLocallyRupert := by
  intro n x d d0 H
  by_contra hL
  obtain ⟨k, c, hc, he, p, hp⟩ := H d (real_inner_self_pos.2 d0) fun u hu => hu.pos hL d0
  have near : ∀ a b : ℝ³, ⟪d, a⟫ < ⟪d, b⟫ → ∀ᶠ w in 𝓝 d, ⟪a, w⟫ < ⟪b, w⟫ := fun a b h => by
    rw [real_inner_comm, real_inner_comm b] at h
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  have ev : ∀ᶠ w in 𝓝 d, ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (c i), w⟫ < ⟪x (c (i - 1)), w⟫ ∨ ⟪x (c i), w⟫ < ⟪x (c (i + 1)), w⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases h1 : i = p
    · exact .of_forall fun _ h => absurd h1 h
    by_cases h2 : i = p + 1
    · exact .of_forall fun _ _ h => absurd h2 h
    rcases hp i h1 h2 with h | h
    · exact (near _ _ h).mono fun _ h _ _ => .inl h
    · exact (near _ _ h).mono fun _ h _ _ => .inr h
  obtain ⟨w, ho, hw⟩ := ((mem_closure_iff_frequently.1 he).and_eventually ev).exists
  exact hL (locallyRupert_of_outline (Nat.le_add_left 2 k) hc ho p hw)

namespace LeverInAnyDirection

variable {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³}

/-- From the other side, the other diagonal is in front. -/
theorem _root_.MinimalityExtra.RisesInView.neg {d : ℝ³} (h : RisesInView x u d) : RisesInView x (-u) (-d) := by
  obtain ⟨r, hr, ho, ⟨y, hy, z, hz, t, ht, e⟩, p, hp, q, hq, s, hs, k⟩ := h
  refine ⟨fun i => r (i + 1), hr.comp (add_left_injective 1), ⟨neg_ne_zero.2 ho.1, fun i => ?_⟩, ⟨z, hz, y, ?_, t, ht, ?_⟩, q, hq, p, ?_, s, hs, ?_⟩
  · obtain ⟨m, m1, m2⟩ := ho.2 (i + 1)
    exact ⟨m, by rw [inner_neg_right, m1, neg_zero], m2⟩
  · exact openSegment_symm ℝ (x (r 0)) (x (r 2)) ▸ hy
  · rw [smul_neg, ← e, neg_sub]
  · exact segment_symm ℝ (x (r 0)) (x (r 2)) ▸ hp
  · rw [smul_neg, ← k, neg_sub]

theorem cross_of_ccw {r : Fin 4 → Fin n} (hr : Function.Injective r) (h : Ccw x u r) :
    (∃ y ∈ openSegment ℝ (x (r 0)) (x (r 2)), ∃ z ∈ openSegment ℝ (x (r 1)) (x (r 3)), ∃ t : ℝ, y - z = t • u) ∧
      0 < det3 (x (r 2) - x (r 0)) (x (r 3) - x (r 1)) u := by
  have h1 : 0 < det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u := h 0 (r 2) (hr.ne (by decide)) (hr.ne (by decide))
  have h3 : 0 < det3 (x (r 1) - x (r 0)) (x (r 3) - x (r 0)) u := h 0 (r 3) (hr.ne (by decide)) (hr.ne (by decide))
  have h4 : 0 < det3 (x (r 2) - x (r 1)) (x (r 3) - x (r 1)) u := h 1 (r 3) (hr.ne (by decide)) (hr.ne (by decide))
  have h2 : 0 < det3 (x (r 3) - x (r 2)) (x (r 0) - x (r 2)) u := h 2 (r 0) (hr.ne (by decide)) (hr.ne (by decide))
  have h2 : 0 < det3 (x (r 2) - x (r 0)) (x (r 3) - x (r 0)) u := h2.trans_eq (by simp only [det3, PiLp.sub_apply]; ring)
  refine ⟨ReciprocalViews.cross4 (s := 1) (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
  refine (add_pos h1 h2).trans_eq ?_
  simp only [det3, PiLp.sub_apply]; ring

/-- The diagonals of a quadrilateral outline cross on the screen, and they are not parallel there. -/
theorem exists_cross {r : Fin 4 → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) :
    (∃ y ∈ openSegment ℝ (x (r 0)) (x (r 2)), ∃ z ∈ openSegment ℝ (x (r 1)) (x (r 3)), ∃ t : ℝ, y - z = t • u) ∧
      det3 (x (r 2) - x (r 0)) (x (r 3) - x (r 1)) u ≠ 0 := by
  rcases ccw_or (by decide) hr h with k | k
  · exact ⟨(cross_of_ccw hr k).1, (cross_of_ccw hr k).2.ne'⟩
  · obtain ⟨⟨y, hy, z, hz, t, e⟩, D⟩ := cross_of_ccw hr k
    refine ⟨⟨y, hy, z, hz, -t, by rw [e, smul_neg, neg_smul]⟩, fun h0 => D.ne' ?_⟩
    calc _ = -det3 (x (r 2) - x (r 0)) (x (r 3) - x (r 1)) u := by simp only [det3, PiLp.neg_apply]; ring
      _ = 0 := by rw [h0, neg_zero]

/-! ### Two older statements -/

/-- The difference of two points of the diagonals. (`ReciprocalViews.det_of_cross` with closed segments.) -/
theorem det_of_segment {a b c d y z : ℝ³} {t : ℝ} (hy : y ∈ segment ℝ a c) (hz : z ∈ segment ℝ b d) (e : y - z = t • u) :
    det3 (c - a) (d - b) (a - b) = t * det3 (c - a) (d - b) u := by
  obtain ⟨p, p', -, -, p1, rfl⟩ := hy
  obtain ⟨r, r', -, -, r1, rfl⟩ := hz
  obtain rfl : p = 1 - p' := by linarith
  obtain rfl : r = 1 - r' := by linarith
  have k : ∀ v, det3 (c - a) (d - b) v = det3 (c - a) (d - b) (v + p' • (c - a) - r' • (d - b)) := fun v => by
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k' : det3 (c - a) (d - b) (t • u) = t * det3 (c - a) (d - b) u := by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  rw [k (a - b), ← k', ← e]
  congr 1; module

/-- The lever along an edge is the case of an edge `d = x 5 - x 1`. -/
theorem leverAlongAnEdge_of_anyDirection (H : LeverInAnyDirectionIsLocallyRupert) : LeverAlongAnEdgeIsLocallyRupert := by
  intro x hx e Q hQ
  refine H 7 x e (sub_ne_zero.2 (hx.ne (by decide))) fun m m0 hm => hQ m m0 ?_
  rintro u ⟨i, j, hi, ho, y, hy, z, hz, t, ht, k⟩
  obtain ⟨⟨y', hy', z', hz', t', k'⟩, D⟩ := exists_cross hi ho
  -- the crossing point is unique
  have e1 := det_of_segment hz hy (t := -t) (u := u) (by rw [neg_smul, ← k, neg_sub])
  have e2 := det_of_segment (openSegment_subset_segment _ _ _ hy') (openSegment_subset_segment _ _ _ hz') k'
  have e3 : t' = -t := mul_right_cancel₀ D (e2.symm.trans e1)
  have R : RisesInView x (-u) (-e) :=
    ⟨_, hi, ⟨neg_ne_zero.2 ho.1, fun i => by
      obtain ⟨m, m1, m2⟩ := ho.2 i
      exact ⟨m, by rw [inner_neg_right, m1, neg_zero], m2⟩⟩, ⟨y', hy', z', hz', t, ht.le, by rw [k', e3, neg_smul, smul_neg]⟩,
      x 1, left_mem_segment _ _ _, x 5, left_mem_segment _ _ _, 1, one_pos, by simp [e]⟩
  have := R.neg
  rw [neg_neg, neg_neg] at this
  exact (hm u this).le

/-- If no diagonal of a quadrilateral is above the other one, then the heights are unimodal. -/
theorem unimodal_of_not_apart {y : Fin 4 → ℝ³} {m : ℝ³} (k : ¬ ReciprocalViews.Apart (y 0) (y 1) (y 2) (y 3) m) :
    ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → ⟪m, y i⟫ < ⟪m, y (i - 1)⟫ ∨ ⟪m, y i⟫ < ⟪m, y (i + 1)⟫ := by
  simp only [ReciprocalViews.Apart, max_le_iff, le_min_iff, not_or, not_and_or, not_le, real_inner_comm m] at k
  have k1 : (⟪m, y 0⟫ < ⟪m, y 3⟫ ∨ ⟪m, y 0⟫ < ⟪m, y 1⟫) ∨ (⟪m, y 2⟫ < ⟪m, y 1⟫ ∨ ⟪m, y 2⟫ < ⟪m, y 3⟫) := by tauto
  have k2 : (⟪m, y 1⟫ < ⟪m, y 0⟫ ∨ ⟪m, y 1⟫ < ⟪m, y 2⟫) ∨ (⟪m, y 3⟫ < ⟪m, y 2⟫ ∨ ⟪m, y 3⟫ < ⟪m, y 0⟫) := by tauto
  open ReciprocalViews in
  rcases k1 with e | e <;> rcases k2 with o | o
  · exact ⟨2, fin4 (fun _ _ => e) (fun _ _ => o) (fun h => absurd rfl h) fun _ h => absurd rfl h⟩
  · exact ⟨1, fin4 (fun _ _ => e) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => o⟩
  · exact ⟨3, fin4 (fun _ h => absurd rfl h) (fun _ _ => o) (fun _ _ => e) fun h => absurd rfl h⟩
  · exact ⟨0, fin4 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => e) fun _ _ => o⟩

/-- Two views that talk back to each other are the case `d = v`: An admissible function is positive at `u`, so the diagonal in front in the view `v` is not above the other one. -/
theorem reciprocalViews_of_anyDirection (H : LeverInAnyDirectionIsLocallyRupert) : ReciprocalViewsAreLocallyRupert := by
  intro n x u v hu hv
  refine H n x v hv.ne_zero fun m m0 hm => ?_
  have mu := hm u hu
  obtain ⟨r, hr, ho, ⟨y, hy, z, hz, t, ht, e⟩, p, hp, q, hq, s, hs, k⟩ := hv
  refine ⟨1, r, hr, subset_closure ho, unimodal_of_not_apart (y := fun i => x (r i)) fun A => ?_⟩
  have down : ⟪p - q, m⟫ < 0 := by
    rw [k, real_inner_smul_left, inner_neg_left, real_inner_comm]
    linarith [mul_pos hs mu]
  have cross : 0 ≤ ⟪y - z, m⟫ := by rw [e, real_inner_smul_left, real_inner_comm]; exact mul_nonneg ht m0.le
  rw [inner_sub_left] at down cross
  open LeverAlongAnEdge ReciprocalViews in
  rcases A with h1 | h1
  · have p1 := le_inner_of_segment (u := m) hp (min_le_left _ _) (min_le_right _ _)
    have q1 := inner_le_of_segment (u := m) hq (le_max_left _ _) (le_max_right _ _)
    linarith
  · have y1 := inner_le_of_segment (u := m) (openSegment_subset_segment _ _ _ hy) (le_max_left _ _) (le_max_right _ _)
    have z1 := le_inner_of_segment (u := m) (openSegment_subset_segment _ _ _ hz) (min_le_left _ _) (min_le_right _ _)
    obtain ⟨a1, a2⟩ := eq_of_openSegment (w := m) hy (le_max_left _ _) (le_max_right _ _) (by linarith)
    obtain ⟨b1, b2⟩ := eq_of_openSegment (w := -m) (M := -min ⟪x (r 1), m⟫ ⟪x (r 3), m⟫) hz (by rw [inner_neg_right]; exact neg_le_neg (min_le_left _ _))
      (by rw [inner_neg_right]; exact neg_le_neg (min_le_right _ _)) (by rw [inner_neg_right]; linarith)
    rw [inner_neg_right] at b1 b2
    have p1 := le_inner_of_segment (u := m) hp a1.ge a2.ge
    have q1 := inner_le_of_segment (u := m) hq (neg_injective b1).le (neg_injective b2).le
    linarith

end LeverInAnyDirection

end MinimalityExtra
