module

public import MinimalityExtra
public import MinimalityExtra.SidePlanes

/-!
# A shadow with two sliding sides opens

Proofs of `ShadowWithSlidingSidesIsFree`, `AnySlidingSidesNextToAViewIsLocallyRupert`, `ViewWithStationaryAreaIsNotFree` and
`ZigzagShadowIsNotFree`, and of `FiveSidedShadowWithSlidingSidesIsFree` and its two versions for views next to a given view.

- `exists_sliding` is the motion for which two lines slide along themselves.
- `freeAt_of_outline`: If a motion moves both ends of every side of the outline to the inner side, then the view is free. The other
  vertices are strictly inside a triangle of corners, or at the crossing of two diagonals (`exists_triangle_or_crossing`). In the
  second case the vertex must not move along one of the diagonals, and a small change of the motion avoids this.
- `row_of_tiltCert`: Conversely, in a free view all corners move to the inner side of their sides.
- `sidesCanSlide_of_five`: The conditions `HasSlidingSides` for five corners are a special case.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SlidingSides

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [slidingVelocity, heightAboveSide, det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-! ## The motion -/

/-- A motion for which the lines `ab` and `cd` slide along themselves: Its velocity across `ab` at the point `v` is
proportional to the height of `v` above the plane at `ab`, and the same for `cd`. -/
theorem exists_sliding (a b c d u : ℝ³) (hK : det3 (b - a) (d - c) u ≠ 0) :
    ∃ ω τ : ℝ³, ∀ v : ℝ³,
      det3 (b - a) (cross ω v + τ) u = -(⟪u, d - c⟫ * heightAboveSide a b u v) ∧
      det3 (d - c) (cross ω v + τ) u = -(⟪u, b - a⟫ * heightAboveSide c d u v) := by
  have row : ∀ m ω τ v : ℝ³, det3 m (cross ω v + τ) u = ⟪ω, u⟫ * ⟪m, v⟫ - ⟪ω, m⟫ * ⟪u, v⟫ + det3 m τ u :=
    fun m ω τ v => by coords
  have height : ∀ p q v : ℝ³, heightAboveSide p q u v =
      ⟪u, v - p⟫ * ⟪q - p, q - p⟫ - ⟪u, q - p⟫ * ⟪q - p, v - p⟫ := fun p q v => by coords
  set m := b - a
  set n := d - c
  -- The turn has given inner products with `u`, `m`, `n`, and the shift has given components across `m` and `n`.
  have turn : ∀ α β γ : ℝ, ∃ ω : ℝ³, ⟪ω, u⟫ = α ∧ ⟪ω, m⟫ = β ∧ ⟪ω, n⟫ = γ := fun α β γ => by
    have e : ∀ x : ℝ³, ⟪(det3 m n u)⁻¹ • (α • cross m n + β • cross n u + γ • cross u m), x⟫ =
        (det3 m n u)⁻¹ * (α * det3 m n x + β * det3 n u x + γ * det3 u m x) := fun x => by coords
    have e1 : det3 n u u = 0 := by coords
    have e2 : det3 u m u = 0 := by coords
    have e3 : det3 m n m = 0 := by coords
    have e4 : det3 n u m = det3 m n u := by coords
    have e5 : det3 u m m = 0 := by coords
    have e6 : det3 m n n = 0 := by coords
    have e7 : det3 n u n = 0 := by coords
    have e8 : det3 u m n = det3 m n u := by coords
    refine ⟨_, (e u).trans ?_, (e m).trans ?_, (e n).trans ?_⟩
    · rw [e1, e2]; field_simp; ring
    · rw [e3, e4, e5]; field_simp; ring
    · rw [e6, e7, e8]; field_simp; ring
  have shift : ∀ α β : ℝ, ∃ τ : ℝ³, det3 m τ u = α ∧ det3 n τ u = β := fun α β => by
    have e : ∀ x : ℝ³, det3 x ((det3 m n u)⁻¹ • (α • n - β • m)) u =
        (det3 m n u)⁻¹ * (α * det3 x n u - β * det3 x m u) := fun x => by coords
    have e1 : ∀ x : ℝ³, det3 x x u = 0 := fun x => by coords
    have e2 : det3 n m u = -det3 m n u := by coords
    refine ⟨_, (e m).trans ?_, (e n).trans ?_⟩
    · rw [e1]; field_simp; ring
    · rw [e1, e2]; field_simp; ring
  obtain ⟨ω, h1, h2, h3⟩ := turn (⟪u, m⟫ * ⟪u, n⟫) (⟪u, n⟫ * ⟪m, m⟫) (⟪u, m⟫ * ⟪n, n⟫)
  obtain ⟨τ, h4, h5⟩ := shift (⟪u, n⟫ * (⟪u, a⟫ * ⟪m, m⟫ - ⟪u, m⟫ * ⟪m, a⟫))
    (⟪u, m⟫ * (⟪u, c⟫ * ⟪n, n⟫ - ⟪u, n⟫ * ⟪n, c⟫))
  refine ⟨ω, τ, fun v => ⟨?_, ?_⟩⟩
  · rw [row, h1, h2, h4, height, inner_sub_right u v a, inner_sub_right m v a]; ring
  · rw [row, h1, h3, h5, height, inner_sub_right u v c, inner_sub_right n v c]; ring

/-- If two sides can slide, then some motion moves both ends of every side to the inner side. -/
theorem exists_motion {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u : ℝ³} {i j : ZMod k} {σ : ℝ} (h : SidesCanSlide r u i j σ) :
    ∃ ω τ : ℝ³, ∀ m, 0 < det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∧
      0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u := by
  obtain ⟨hK, hr⟩ := h
  obtain ⟨ω, τ, hM⟩ := exists_sliding (r i) (r (i + 1)) (r j) (r (j + 1)) u hK
  have zero1 : ∀ p q : ℝ³, heightAboveSide p q u p = 0 := fun p q => by coords
  have zero2 : ∀ p q : ℝ³, heightAboveSide p q u q = 0 := fun p q => by coords
  have plucker : ∀ m n w y : ℝ³, det3 m n u * det3 w y u = det3 w n u * det3 m y u - det3 w m u * det3 n y u :=
    fun m n w y => by coords
  have anti : ∀ x y : ℝ³, det3 x y u = -det3 y x u := fun x y => by coords
  set m := r (i + 1) - r i with hm
  set n := r (j + 1) - r j with hn
  -- The velocity across any direction.
  have vel : ∀ w v : ℝ³, det3 m n u * det3 w (cross ω v + τ) u =
      -slidingVelocity (r i) (r (i + 1)) (r j) (r (j + 1)) u w v := fun w v => by
    rw [plucker, (hM v).1, (hM v).2, slidingVelocity, ← hm, ← hn, anti m w]; ring
  -- The shift.
  have lin : ∀ (w v : ℝ³) (L : ℝ), det3 w (cross (L • -(σ * det3 m n u) • ω) v +
      (L • -(σ * det3 m n u) • τ + det3 m n u • (n - m))) u =
      L * -(σ * (det3 m n u * det3 w (cross ω v + τ) u)) + det3 m n u * det3 w (n - m) u := fun w v L => by
    generalize det3 m n u = D
    coords
  have pos : 0 < det3 m n u * det3 m n u := mul_self_pos.2 hK
  have s1 : det3 m (n - m) u = det3 m n u := by coords
  have s2 : det3 n (n - m) u = det3 m n u := by coords
  obtain ⟨L, hL⟩ := Minimality.Split.exists_large (ι := ZMod k × Bool)
    (fun t => -(σ * (det3 m n u * det3 (r (t.1 + 1) - r t.1) (cross ω (r (if t.2 then t.1 + 1 else t.1)) + τ) u)))
    (fun t => det3 m n u * det3 (r (t.1 + 1) - r t.1) (n - m) u) (by
      rintro ⟨l, b⟩
      by_cases hi : l = i
      · subst hi
        refine Or.inr ⟨?_, by simpa only [← hm, s1] using pos⟩
        cases b <;> simp [← hm, (hM _).1, zero1, zero2]
      by_cases hj : l = j
      · subst hj
        refine Or.inr ⟨?_, by simpa only [← hn, s2] using pos⟩
        cases b <;> simp [← hn, (hM _).2, zero1, zero2]
      refine Or.inl ?_
      have := hr l hi hj
      cases b
      · simp only [vel, Bool.false_eq_true, ite_false]; linarith [this.1]
      · simp only [vel, ite_true]; linarith [this.2])
  refine ⟨L • -(σ * det3 m n u) • ω, L • -(σ * det3 m n u) • τ + det3 m n u • (n - m), fun l => ⟨?_, ?_⟩⟩
  · rw [lin]; exact hL (l, false)
  · rw [lin]; exact hL (l, true)

/-! ## Points inside the outline -/

/-- A closed polygon runs counterclockwise around a point: Then the point is strictly inside a triangle of three corners, or it is
the crossing of two diagonals. The number `D i j` is the cross product of the directions from the point to the corners `i`, `j`. -/
theorem exists_triangle_or_crossing {k : ℕ} [NeZero k] (p : ZMod k → ℝ³) (u : ℝ³)
    (h : ∀ m, 0 < det3 (p m) (p (m + 1)) u) :
    (∃ a b c, 0 < det3 (p a) (p b) u ∧ 0 < det3 (p b) (p c) u ∧ 0 < det3 (p c) (p a) u) ∨
    ∃ a b c d, 0 < det3 (p a) (p b) u ∧ 0 < det3 (p b) (p c) u ∧ 0 < det3 (p c) (p d) u ∧ 0 < det3 (p d) (p a) u ∧
      det3 (p a) (p c) u = 0 ∧ det3 (p b) (p d) u = 0 := by
  have anti : ∀ x y : ℝ³, det3 x y u = -det3 y x u := fun x y => by coords
  have pl : ∀ x y z w : ℝ³, det3 x y u * det3 z w u - det3 x z u * det3 y w u + det3 x w u * det3 y z u = 0 :=
    fun x y z w => by coords
  -- The first corner that is not less than half a turn after the corner `0`.
  have hex : ∃ n : ℕ, 1 ≤ n ∧ det3 (p 0) (p (n : ZMod k)) u ≤ 0 :=
    ⟨k, NeZero.one_le, by rw [ZMod.natCast_self]; exact le_of_eq (by coords)⟩
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (m := m) hex
  generalize Nat.find hex = n at h1 h2 hmin
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn : n ≠ 0 := by
    rintro rfl
    have := h 0
    simp only [zero_add, Nat.cast_one] at h2 this
    linarith
  have h3 : 0 < det3 (p 0) (p (n : ZMod k)) u := by
    have := hmin n (by omega)
    push Not at this
    exact this (by omega)
  rw [Nat.cast_succ] at h2
  have h4 := h n
  have h5 := h (n + 1)
  rcases h2.lt_or_eq with h2 | h2
  · exact Or.inl ⟨0, n, n + 1, h3, h4, by rw [anti]; linarith⟩
  -- The corner `n + 1` is opposite to the corner `0`.
  have h6 : 0 < det3 (p (n + 1 + 1)) (p 0) u := by
    have := pl (p 0) (p n) (p (n + 1)) (p (n + 1 + 1))
    rw [h2, zero_mul, sub_zero, anti (p 0) (p (n + 1 + 1))] at this
    exact pos_of_mul_pos_left (by linarith [mul_pos h3 h5]) h4.le
  rcases lt_trichotomy (det3 (p n) (p (n + 1 + 1)) u) 0 with h7 | h7 | h7
  · exact Or.inl ⟨n, n + 1, n + 1 + 1, h4, h5, by rw [anti]; linarith⟩
  · exact Or.inr ⟨0, n, n + 1, n + 1 + 1, h3, h4, h5, h6, h2, h7⟩
  · exact Or.inl ⟨0, n, n + 1 + 1, h3, h7, h6⟩

/-- For a small `ε > 0`, `α + ε β + ε² γ` is not zero, unless all three numbers are zero. -/
theorem eventually_ne_zero (α β γ : ℝ) (h : ¬ (α = 0 ∧ β = 0 ∧ γ = 0)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, α + ε * (β + ε * γ) ≠ 0 := by
  by_cases h1 : α = 0
  · subst h1
    by_cases h2 : β = 0
    · subst h2
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : ε ≠ 0 := ne_of_gt hε
      simp only [zero_add]
      exact mul_ne_zero hε (mul_ne_zero hε (by simpa using h))
    · have c : Continuous fun ε : ℝ => β + ε * γ := by fun_prop
      have := (c.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using h2)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with ε hε h3
      rw [zero_add]
      exact mul_ne_zero (ne_of_gt hε) h3
  · have c : Continuous fun ε : ℝ => α + ε * (β + ε * γ) := by fun_prop
    exact nhdsWithin_le_nhds ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using h1))

/-- If a motion moves both ends of every side of the outline to the inner side, then the view is free. -/
theorem freeAt_of_outline {V : Finset ℝ³} {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u ω τ : ℝ³} (hr : ∀ m, r m ∈ V)
    (hs : ∀ m, IsStrictSide V (r m) (r (m + 1)) u) {i j : ZMod k} (hK : det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0)
    (hM : ∀ m, 0 < det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∧
      0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u) : FreeAt V u := by
  set p := r (i + 1) - r i with hp
  set q := r (j + 1) - r j with hq
  have anti : ∀ x y : ℝ³, det3 x y u = -det3 y x u := fun x y => by coords
  -- Change the shift a little, so that no vertex moves along a line to another vertex.
  have e : ∀ (ε : ℝ) (w v : ℝ³), det3 w (cross ω v + (τ + (ε • p + (ε * ε) • q))) u =
      det3 w (cross ω v + τ) u + ε * (det3 w p u + ε * det3 w q u) := fun ε w v => by coords
  have span : ∀ w z : ℝ³, det3 p q u * det3 w z u = det3 z q u * det3 w p u + det3 p z u * det3 w q u :=
    fun w z => by coords
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m, 0 < det3 (r (m + 1) - r m) (cross ω (r m) + (τ + (ε • p + (ε * ε) • q))) u ∧
      0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + (τ + (ε • p + (ε * ε) • q))) u := by
    refine eventually_all.2 fun m => ?_
    have key : ∀ v, 0 < det3 (r (m + 1) - r m) (cross ω v + τ) u → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < det3 (r (m + 1) - r m) (cross ω v + (τ + (ε • p + (ε * ε) • q))) u := fun v hv => by
      simp only [e]
      have c : Continuous fun ε : ℝ => det3 (r (m + 1) - r m) (cross ω v + τ) u +
        ε * (det3 (r (m + 1) - r m) p u + ε * det3 (r (m + 1) - r m) q u) := by fun_prop
      exact nhdsWithin_le_nhds ((c.continuousAt (x := 0)).eventually_const_lt (by simpa using hv))
    exact (key _ (hM m).1).and (key _ (hM m).2)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ V, ∀ m, (∃ z, det3 (r m - x) z u ≠ 0) →
      det3 (r m - x) (cross ω x + (τ + (ε • p + (ε * ε) • q))) u ≠ 0 := by
    refine (Finset.eventually_all V).2 fun x _ => eventually_all.2 fun m => ?_
    by_cases hz : ∃ z, det3 (r m - x) z u ≠ 0
    · obtain ⟨z, hz⟩ := hz
      simp only [e]
      refine (eventually_ne_zero _ _ _ ?_).mono fun ε h _ => h
      rintro ⟨-, h1, h2⟩
      have := span (r m - x) z
      rw [h1, h2, mul_zero, mul_zero, add_zero] at this
      exact mul_ne_zero hK hz this
    · exact Eventually.of_forall fun _ h => absurd h hz
  obtain ⟨ε, hM', hne⟩ := (ev1.and ev2).exists
  clear ev1 ev2 hM
  generalize τ + (ε • p + (ε * ε) • q) = τ' at hM' hne
  refine ⟨ω, τ', fun x hx => ?_⟩
  by_cases hc : ∃ m, x = r m
  · -- A corner.
    obtain ⟨l, rfl⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by ring⟩
    refine Or.inl ⟨r m, hr m, r (m + 1 + 1), hr _, ?_, (hM' (m + 1)).1, (hM' m).2⟩
    have hne1 : ∀ m, r m ≠ r (m + 1) := fun m h0 => by
      have := (hM' m).1
      rw [← h0, sub_self] at this
      have h1 : ∀ y : ℝ³, det3 0 y u = 0 := fun y => by simp [det3]
      rw [h1] at this; exact this.false
    refine hs (m + 1) _ (hr m) (hne1 m) fun h0 => ?_
    -- If the outline goes back to the same corner, then it has only two corners.
    have two : ∀ v ∈ V, v = r m ∨ v = r (m + 1) := fun v hv => by
      by_contra h1
      push Not at h1
      have a1 := hs m v hv h1.1 h1.2
      have a2 := hs (m + 1) v hv h1.2 (by rw [← h0]; exact h1.1)
      rw [← h0] at a2
      have : det3 (r m - r (m + 1)) (v - r (m + 1)) u = -det3 (r (m + 1) - r m) (v - r m) u := by coords
      linarith
    have par : ∀ l, ∃ t : ℝ, r (l + 1) - r l = t • (r (m + 1) - r m) := fun l => by
      rcases two _ (hr l) with h1 | h1 <;> rcases two _ (hr (l + 1)) with h2 | h2 <;> rw [h1, h2]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by module⟩
      · exact ⟨0, by simp⟩
    obtain ⟨s, hs'⟩ := par i
    obtain ⟨t, ht'⟩ := par j
    refine hK ?_
    rw [hp, hq, hs', ht']; coords
  -- Another vertex, strictly inside.
  push Not at hc
  have hin : ∀ m, 0 < det3 (r m - x) (r (m + 1) - x) u := fun m => by
    have := hs m x hx (hc _) (hc _)
    have e1 : det3 (r m - x) (r (m + 1) - x) u = det3 (r (m + 1) - r m) (x - r m) u := by coords
    rwa [e1]
  rcases exists_triangle_or_crossing (fun m => r m - x) u hin with ⟨a, b, c, h1, h2, h3⟩ | ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
  · have t : ∀ y z : ℝ³, det3 (z - y) (x - y) u = det3 (y - x) (z - x) u := fun y z => by coords
    refine Or.inr ⟨r a, hr a, r b, hr b, r c, hr c, ?_, by rwa [t], by rwa [t], by rwa [t]⟩
    have : det3 (r b - r a) (r c - r a) u =
        det3 (r a - x) (r b - x) u + det3 (r b - x) (r c - x) u + det3 (r c - x) (r a - x) u := by coords
    rw [this]; positivity
  · -- The crossing of two diagonals: The vertex moves into one of the four sectors.
    set M := cross ω x + τ'
    have pl : ∀ y z w : ℝ³, det3 y M u * det3 z w u - det3 z M u * det3 y w u + det3 w M u * det3 y z u = 0 :=
      fun y z w => by coords
    have cone : ∀ y ∈ V, ∀ z ∈ V, 0 < det3 (y - x) (z - x) u → 0 < det3 (y - x) M u → det3 (z - x) M u < 0 →
        TiltCert V u ω τ' x := fun y hy z hz g1 g2 g3 => by
      refine Or.inl ⟨z, hz, y, hy, g1, g2, ?_⟩
      have : det3 (x - z) M u = -det3 (z - x) M u := by coords
      change 0 < det3 (x - z) M u
      linarith
    have k1 := pl (r a - x) (r b - x) (r c - x)
    have k2 := pl (r b - x) (r c - x) (r d - x)
    rw [h5, mul_zero, sub_zero] at k1
    rw [h6, mul_zero, sub_zero] at k2
    rcases lt_or_gt_of_ne (hne x hx a ⟨_, h1.ne'⟩) with ha | ha <;>
      rcases lt_or_gt_of_ne (hne x hx b ⟨_, h2.ne'⟩) with hb | hb
    · exact cone _ (hr d) _ (hr a) h4 (pos_of_mul_pos_left (by linarith [mul_pos (neg_pos.2 hb) h3]) h2.le) ha
    · refine cone _ (hr c) _ (hr d) h3 (pos_of_mul_pos_left (by linarith [mul_pos (neg_pos.2 ha) h2]) h1.le) ?_
      exact neg_pos.1 (pos_of_mul_pos_left (b := det3 (r b - x) (r c - x) u) (by linarith [mul_pos hb h3]) h2.le)
    · exact cone _ (hr a) _ (hr b) h1 ha hb
    · refine cone _ (hr b) _ (hr c) h2 hb ?_
      exact neg_pos.1 (pos_of_mul_pos_left (b := det3 (r a - x) (r b - x) u) (by linarith [mul_pos ha h2]) h1.le)

/-! ## Two sliding sides -/

theorem _root_.MinimalityExtra.shadowWithSlidingSidesIsFree : ShadowWithSlidingSidesIsFree := by
  intro V k r u i j σ hk hr hs h
  have : NeZero k := ⟨hk⟩
  have hu : u ≠ 0 := by rintro rfl; exact h.1 (by simp [det3])
  obtain ⟨ω, τ, hM⟩ := exists_motion h
  have hf := freeAt_of_outline hr hs h.1 hM
  exact ⟨hf, SidePlanes.isLocallyRupert_of_freeAt hu hf⟩

/-- If two sides can slide at a view, then they can slide at all views next to it. -/
theorem eventually_sidesCanSlide {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u : ℝ³} {i j : ZMod k} {σ : ℝ}
    (h : SidesCanSlide r u i j σ) (w : ℝ³) : ∀ᶠ t : ℝ in 𝓝[>] 0, SidesCanSlide r (u + t • w) i j σ := by
  have cu : Continuous fun t : ℝ => u + t • w := by fun_prop
  have cd : ∀ x y : ℝ³, Continuous fun v : ℝ³ => det3 x y v := fun x y => by unfold det3; fun_prop
  have cv : ∀ a b c d x v : ℝ³, Continuous fun y : ℝ³ => σ * slidingVelocity a b c d y x v := fun a b c d x v => by
    have ch : ∀ p q : ℝ³, Continuous fun y : ℝ³ => heightAboveSide p q y v := fun p q => by
      have : ∀ y : ℝ³, heightAboveSide p q y v = det3 y (q - p) (cross (v - p) (q - p)) := fun y => by coords
      simp only [this]; unfold det3; fun_prop
    have := ch a b
    have := ch c d
    have := cd (b - a) x
    have := cd x (d - c)
    unfold slidingVelocity; fun_prop
  have h0 : SidesCanSlide r (u + (0 : ℝ) • w) i j σ := by rwa [zero_smul, add_zero]
  refine ((((cd _ _).comp cu).continuousAt (x := 0)).eventually_ne h0.1).filter_mono nhdsWithin_le_nhds |>.and
    (eventually_all.2 fun m => ?_)
  by_cases h1 : m = i
  · exact Eventually.of_forall fun _ h => absurd h1 h
  by_cases h2 : m = j
  · exact Eventually.of_forall fun _ _ h => absurd h2 h
  have h3 := h0.2 m h1 h2
  filter_upwards [nhdsWithin_le_nhds ((((cv _ _ _ _ _ _).comp cu).continuousAt (x := 0)).eventually_const_lt h3.1),
    nhdsWithin_le_nhds ((((cv _ _ _ _ _ _).comp cu).continuousAt (x := 0)).eventually_const_lt h3.2)] with t t1 t2 _ _
  exact ⟨t1, t2⟩

/-- A side of the shadow along `u + t w`, for small `t > 0`. -/
theorem eventually_isStrictSide {V : Finset ℝ³} {p q u w : ℝ³} (h : ∀ v ∈ V, v ≠ p → v ≠ q →
      0 < det3 (q - p) (v - p) u ∨ det3 (q - p) (v - p) u = 0 ∧ 0 < det3 (q - p) (v - p) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsStrictSide V p q (u + t • w) := by
  refine (Finset.eventually_all V).2 fun v hv => ?_
  by_cases h1 : v = p
  · exact Eventually.of_forall fun _ h => absurd h1 h
  by_cases h2 : v = q
  · exact Eventually.of_forall fun _ _ h => absurd h2 h
  have e : ∀ t : ℝ, det3 (q - p) (v - p) (u + t • w) = det3 (q - p) (v - p) u + t * det3 (q - p) (v - p) w :=
    fun t => by coords
  rcases h v hv h1 h2 with h3 | ⟨h3, h4⟩
  · have hcont : Continuous fun t : ℝ => det3 (q - p) (v - p) u + t * det3 (q - p) (v - p) w := by fun_prop
    have := (hcont.continuousAt (x := 0)).eventually_const_lt (by simpa using h3)
    filter_upwards [nhdsWithin_le_nhds this] with t ht _ _
    rw [e]; exact ht
  · filter_upwards [self_mem_nhdsWithin] with t ht _ _
    rw [e, h3, zero_add]; exact mul_pos ht h4

theorem _root_.MinimalityExtra.anySlidingSidesNextToAViewIsLocallyRupert : AnySlidingSidesNextToAViewIsLocallyRupert := by
  intro V k r u w i j σ hk hr hs h
  have : NeZero k := ⟨hk⟩
  obtain ⟨t, t1, t2⟩ :=
    ((eventually_all.2 fun m => eventually_isStrictSide (hs m)).and (eventually_sidesCanSlide h w)).exists
  exact (shadowWithSlidingSidesIsFree V k r _ i j σ hk hr t1 t2).2

/-! ## Stationary area -/

/-- If all vertices are on one side of the line through `x` with the direction `w`, then in a free view `x` moves to this side,
unless `w` is a point on the screen. -/
theorem row_of_tiltCert {V : Finset ℝ³} {u ω τ x w : ℝ³} (h : TiltCert V u ω τ x) (hw : ∀ v ∈ V, 0 ≤ det3 w (v - x) u) :
    0 < det3 w (cross ω x + τ) u ∨ ∀ z, det3 w z u = 0 := by
  -- If two vertices in different directions from `x` are on the line, then `w` is a point on the screen.
  have deg : ∀ y z : ℝ³, det3 y z u ≠ 0 → det3 w y u = 0 → det3 w z u = 0 → ∀ v, det3 w v u = 0 := fun y z g1 g2 g3 v => by
    have : det3 y z u * det3 w v u = det3 v z u * det3 w y u + det3 y v u * det3 w z u := by coords
    rw [g2, g3, mul_zero, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left g1
  rcases h with ⟨y, hy, z, hz, h1, h2, h3⟩ | ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩
  · have e : det3 (z - x) (y - x) u * det3 w (cross ω x + τ) u =
        det3 (x - y) (cross ω x + τ) u * det3 w (z - x) u + det3 (z - x) (cross ω x + τ) u * det3 w (y - x) u := by coords
    have g1 := hw y hy
    have g2 := hw z hz
    rcases g1.lt_or_eq with g1 | g1
    · exact Or.inl (pos_of_mul_pos_right (e ▸ by positivity) h1.le)
    rcases g2.lt_or_eq with g2 | g2
    · exact Or.inl (pos_of_mul_pos_right (e ▸ by positivity) h1.le)
    exact Or.inr (deg _ _ h1.ne' g2.symm g1.symm)
  · have e : det3 (c - b) (x - b) u * det3 w (a - x) u + det3 (a - c) (x - c) u * det3 w (b - x) u +
        det3 (b - a) (x - a) u * det3 w (c - x) u = 0 := by coords
    have g1 := mul_nonneg h3.le (hw a ha)
    have g2 := mul_nonneg h4.le (hw b hb)
    have g3 := mul_nonneg h2.le (hw c hc)
    have k1 : det3 w (a - x) u = 0 := (mul_eq_zero.1 (by linarith)).resolve_left h3.ne'
    have k2 : det3 w (b - x) u = 0 := (mul_eq_zero.1 (by linarith)).resolve_left h4.ne'
    have : det3 (a - x) (b - x) u = det3 (b - a) (x - a) u := by coords
    exact Or.inr (deg _ _ (this ▸ h2.ne') k1 k2)

/-- A sum of differences around a closed path. -/
theorem sum_shift {k : ℕ} [NeZero k] (f : ZMod k → ℝ) : ∑ m, f (m + 1) = ∑ m, f m :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) f

/-- The general form: It is enough that the sum of the sides, each with the sum of the heights of its ends as weight, is zero. -/
theorem not_freeAt_of_moment {V : Finset ℝ³} {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u : ℝ³} (hr : ∀ m, r m ∈ V)
    (hs : ∀ m, ∀ v ∈ V, 0 ≤ det3 (r (m + 1) - r m) (v - r m) u)
    (hne : ∃ m, ∃ v ∈ V, 0 < det3 (r (m + 1) - r m) (v - r m) u)
    (h : ∀ x : ℝ³, ∑ m, (⟪u, r m⟫ + ⟪u, r (m + 1)⟫) * (⟪x, r (m + 1)⟫ - ⟪x, r m⟫) = 0) : ¬ FreeAt V u := by
  rintro ⟨ω, τ, hf⟩
  have row : ∀ m, (0 < det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∨ ∀ z, det3 (r (m + 1) - r m) z u = 0) ∧
      (0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u ∨ ∀ z, det3 (r (m + 1) - r m) z u = 0) := fun m => by
    refine ⟨row_of_tiltCert (hf _ (hr m)) (hs m), row_of_tiltCert (hf _ (hr (m + 1))) fun v hv => ?_⟩
    have : det3 (r (m + 1) - r m) (v - r (m + 1)) u = det3 (r (m + 1) - r m) (v - r m) u := by coords
    rw [this]; exact hs m v hv
  have e : ∀ m, det3 (r (m + 1) - r m) (cross ω (r m) + τ) u + det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u =
      ⟪ω, u⟫ * (⟪r (m + 1), r (m + 1)⟫ - ⟪r m, r m⟫) + 2 * (det3 (r (m + 1)) τ u - det3 (r m) τ u) -
        (⟪u, r m⟫ + ⟪u, r (m + 1)⟫) * (⟪ω, r (m + 1)⟫ - ⟪ω, r m⟫) := fun m => by coords
  have total : ∑ m, (det3 (r (m + 1) - r m) (cross ω (r m) + τ) u +
      det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u) = 0 := by
    simp only [e]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, h ω,
      sum_shift fun m => ⟪r m, r m⟫, sum_shift fun m => det3 (r m) τ u]
    ring
  refine total.not_gt (sum_pos' (fun m _ => ?_) ?_)
  · obtain ⟨h1 | h1, h2 | h2⟩ := row m
    · positivity
    · rw [h2, h2, add_zero]
    · rw [h1, h1, add_zero]
    · rw [h1, h1, add_zero]
  · obtain ⟨m, v, -, hv⟩ := hne
    have h3 : ¬ ∀ z, det3 (r (m + 1) - r m) z u = 0 := fun h0 => hv.ne' (h0 _)
    exact ⟨m, mem_univ _, add_pos ((row m).1.resolve_right h3) ((row m).2.resolve_right h3)⟩

theorem _root_.MinimalityExtra.viewWithStationaryAreaIsNotFree : ViewWithStationaryAreaIsNotFree := by
  intro V k _ r u c hr hs hne h
  refine not_freeAt_of_moment hr hs hne fun x => ?_
  have e : ∀ m, (⟪u, r m⟫ + ⟪u, r (m + 1)⟫) * (⟪x, r (m + 1)⟫ - ⟪x, r m⟫) =
      (⟪u, r (m + 1)⟫ * ⟪x, r (m + 1)⟫ - ⟪u, r m⟫ * ⟪x, r m⟫) + ⟪cross x u, cross (r m) (r (m + 1))⟫ * -1 :=
    fun m => by coords
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_shift fun m => ⟪u, r m⟫ * ⟪x, r m⟫, sub_self, ← sum_mul, ← inner_sum, h]
  coords

theorem _root_.MinimalityExtra.zigzagShadowIsNotFree : ZigzagShadowIsNotFree := by
  intro V k _ r u s hr hs hne h
  refine not_freeAt_of_moment hr hs hne fun x => ?_
  simp only [h]
  rw [← mul_sum, sum_sub_distrib, sum_shift fun m => ⟪x, r m⟫, sub_self, mul_zero]

/-! ## Five corners

In `HasSlidingSides`, the sides `ab` and `de` can slide (`sidesCanSlide_of_five`). The conditions for the ends of the other three
sides are inequalities between the heights above the two planes at `ab` and `de` (`heightAboveSide`). Two of them are not
assumed, and `row_cd_at_d` and `row_bc_at_c` derive them, in coordinates on the screen along `ab` and across it. -/

/-! ### The two rows that follow from the others

Coordinates on the screen: `b` is the origin, the first axis is along `ab` (length `E`), the second is across it,
and `N > 0` is the scale of the second. `g` is `e - d`, with height `k`. The heights of `a`, `c`, `b` above
`b`, `b`, `d` are `p`, `h`, `s`. -/

/-- The row of the side `cd` at `d`. -/
theorem row_cd_at_d {E N p k s gx gy dx dy : ℝ} (hE : 0 < E) (hN : 0 < N) (hp : 0 < p) (hk : 0 < k) (hs : 0 < s)
    (hgy : gy < 0) (hdy : 0 < dy)
    (h1 : 0 < (gx ^ 2 + N * gy ^ 2) * s + k * (gx * dx + N * gy * dy))
    (h2 : (gx ^ 2 + N * gy ^ 2) * (p + s) + k * (gx * (E + dx) + N * gy * dy) < 0) : p * dx < E * s := by
  have hG : 0 < gx ^ 2 + N * gy ^ 2 := by have := mul_pos hN (pow_pos (neg_pos.2 hgy) 2); linarith only [this, sq_nonneg gx]
  have h3 : (gx ^ 2 + N * gy ^ 2) * p < k * E * -gx := by linarith
  have hgx : 0 < -gx := by
    by_contra h
    have := mul_nonneg (mul_pos hk hE).le (by linarith : (0:ℝ) ≤ gx)
    linarith only [h1, h2, this, mul_pos hG hp]
  by_contra h
  rw [not_lt] at h
  have h4 : 0 < k * N * -gy * dy := by have := neg_pos.2 hgy; positivity
  have h5 : k * -gx * dx < (gx ^ 2 + N * gy ^ 2) * s := by linarith
  have h6 := mul_lt_mul_of_pos_right h5 hp
  have h7 := mul_lt_mul_of_pos_right h3 hs
  have h8 := mul_le_mul_of_nonneg_left h (mul_pos hk hgx).le
  linarith

/-- The row of the side `bc` at `c`. The numbers `P` and `R` are the heights of `c` above the two planes. -/
theorem row_bc_at_c {E N p k s h gx gy dx dy qx qy P R : ℝ} (hE : 0 < E) (hN : 0 < N) (hp : 0 < p) (hk : 0 < k)
    (hs : 0 < s) (hh : 0 < h) (hgy : gy < 0) (hqy : 0 < qy) (hgx : gx < 0)
    (h1 : 0 < (gx ^ 2 + N * gy ^ 2) * s + k * (gx * dx + N * gy * dy))
    (hP : P = E * h + p * qx)
    (hR : R = (gx ^ 2 + N * gy ^ 2) * (h + s) - k * (gx * (qx - dx) + N * gy * (qy - dy)))
    (hqf : 0 < qx * (dy - qy) - qy * (dx - qx)) (hfg : 0 < (dx - qx) * gy - (dy - qy) * gx)
    (hT : 0 < -((dx - qx) * gy - (dy - qy) * gx) * k * P + (dy - qy) * p * R) :
    0 < -(qx * gy - qy * gx) * k * P + qy * p * R := by
  have hG : 0 < gx ^ 2 + N * gy ^ 2 := by have := mul_pos hN (pow_pos (neg_pos.2 hgy) 2); linarith only [this, sq_nonneg gx]
  have hgy' := neg_pos.2 hgy
  have hgx' := neg_pos.2 hgx
  -- If `P < 0` then `c` is to the left of `b`, and both terms are positive as soon as `R` is.
  have key : P < 0 → 0 < R → 0 < -(qx * gy - qy * gx) * k * P + qy * p * R := fun h1 h2 => by
    have hqx : 0 < -qx := by
      by_contra h3
      have := mul_nonneg hp.le (by linarith : (0:ℝ) ≤ qx)
      linarith [mul_pos hE hh]
    have h4 : 0 < qx * gy - qy * gx := by linarith [mul_pos hqx hgy', mul_pos hqy hgx']
    linarith [mul_pos (mul_pos h4 hk) (neg_pos.2 h1), mul_pos (mul_pos hqy hp) h2]
  -- If the sides `cd` and `de` make an acute turn, then `R > 0`.
  have hRpos : 0 < gx * (dx - qx) + N * gy * (dy - qy) → 0 < R := fun h1 => by
    rw [hR]; linarith [mul_pos hG (add_pos hh hs), mul_pos hk h1]
  rcases le_or_gt (dy - qy) 0 with hf | hf
  · have h1 : 0 ≤ (dy - qy) * gx := mul_nonneg_of_nonpos_of_nonpos hf hgx.le
    have h2 : dx - qx < 0 := by
      by_contra h
      linarith [mul_nonneg (not_lt.1 h) hgy'.le]
    have h3 : 0 < R := hRpos (by
      linarith [mul_pos hgx' (neg_pos.2 h2), mul_nonneg (mul_pos hN hgy').le (neg_nonneg.2 hf)])
    refine key ?_ h3
    by_contra h4
    linarith [mul_nonneg (mul_pos hfg hk).le (not_lt.1 h4), mul_nonneg (mul_nonneg (neg_nonneg.2 hf) hp.le) h3.le]
  · rcases lt_or_ge P 0 with h1 | h1
    · refine key h1 ?_
      by_contra h2
      have hqx : 0 < -qx := by
        by_contra h3
        have := mul_nonneg hp.le (by linarith : (0:ℝ) ≤ qx)
        linarith [mul_pos hE hh]
      have h4 : 0 < qx * gy - qy * gx := by linarith [mul_pos hqx hgy', mul_pos hqy hgx']
      have h5 : 0 < gx * qx + N * gy * qy := by
        refine pos_of_mul_pos_right (a := k) ?_ hk.le
        rw [hR] at h2
        linarith [mul_pos hG hh]
      refine h2 (hRpos (pos_of_mul_pos_right (a := qx * gy - qy * gx) ?_ h4.le))
      linarith [mul_pos hfg h5, mul_pos hqf hG]
    · refine pos_of_mul_pos_right (a := dy - qy) ?_ hf.le
      linarith [mul_pos hqy hT, mul_nonneg (mul_pos (mul_pos hgy' hqf) hk).le h1]

/-! ### Coordinates on the screen -/

/-- The inner product on the screen, up to the factor `⟪u, u⟫`. -/
noncomputable def scr (u x y : ℝ³) : ℝ := ⟪u, u⟫ * ⟪x, y⟫ - ⟪u, x⟫ * ⟪u, y⟫

theorem scr_eq (u x y : ℝ³) : scr u x y = ⟪cross u x, cross u y⟫ := by unfold scr; coords

theorem scr_self_pos {u m c : ℝ³} (h : det3 m c u ≠ 0) : 0 < scr u m m := by
  rw [scr_eq]
  refine real_inner_self_pos.2 fun h0 => h ?_
  have : det3 m c u = ⟪cross u m, c⟫ := by coords
  rw [this, h0, inner_zero_left]

/-- Coordinates on the screen, along `m` and across it: the determinant. -/
theorem planar (u m x y : ℝ³) : scr u m m * det3 x y u = scr u m x * det3 m y u - det3 m x u * scr u m y := by
  unfold scr; coords

/-- Coordinates on the screen, along `m` and across it: the inner product. -/
theorem scr_mul_scr (u m x y : ℝ³) :
    scr u m m * scr u x y = scr u m x * scr u m y + ⟪u, u⟫ * (det3 m x u * det3 m y u) := by
  -- Lagrange's identity for the vectors `u × m`, `u × x`, and their cross products, which are multiples of `u`.
  have h1 : ∀ p q r : ℝ³, ⟪p, p⟫ * ⟪q, r⟫ = ⟪p, q⟫ * ⟪p, r⟫ + ⟪cross p q, cross p r⟫ := fun p q r => by coords
  have h2 : ∀ x : ℝ³, cross (cross u m) (cross u x) = det3 m x u • u := fun x => by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
  rw [scr_eq, scr_eq, scr_eq, scr_eq, h1, h2, h2, real_inner_smul_left, real_inner_smul_right]; ring

theorem height_eq (p q u v : ℝ³) : ⟪u, u⟫ * heightAboveSide p q u v =
    ⟪u, v - p⟫ * scr u (q - p) (q - p) - ⟪u, q - p⟫ * scr u (q - p) (v - p) := by
  have : heightAboveSide p q u v = ⟪u, v - p⟫ * ⟪q - p, q - p⟫ - ⟪u, q - p⟫ * ⟪q - p, v - p⟫ := by coords
  rw [this]; unfold scr; ring

/-- The height above the plane at `pq`, measured from `q`. -/
theorem height_eq' (p q u v : ℝ³) : ⟪u, u⟫ * heightAboveSide p q u v =
    ⟪u, v - q⟫ * scr u (q - p) (q - p) - ⟪u, q - p⟫ * scr u (q - p) (v - q) := by
  have h : v - p = (v - q) + (q - p) := by abel
  rw [height_eq, h]; simp only [scr, inner_add_right]; ring

/-- The outline with five corners. -/
def five (a b c d e : ℝ³) : ZMod 5 → ℝ³ := (![a, b, c, d, e] : Fin 5 → ℝ³)

theorem forall_five {P : ZMod 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ m, P m := fun m => by
  change Fin 5 at m
  fin_cases m <;> assumption

/-- The sides `ab` and `de` can slide: Of the six conditions at the sides `bc`, `cd`, `ea`, four are assumed. -/
theorem sidesCanSlide_of_five {a b c d e u : ℝ³} {σ : ℝ} (h : HasSlidingSides a b c d e u σ)
    (hbc : 0 < det3 (b - a) (c - a) u) (hbd : 0 < det3 (b - a) (d - a) u) (hbe : 0 < det3 (b - a) (e - a) u)
    (hcd : 0 < det3 (c - b) (d - b) u) (hde : 0 < det3 (d - c) (e - c) u) (hda : 0 < det3 (e - d) (a - d) u) :
    SidesCanSlide (five a b c d e) u 0 3 (-1) := by
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := h
  have hσ : σ ≠ 0 := by rintro rfl; simp at hp
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hu : u ≠ 0 := by rintro rfl; simp at hp
  have hN : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hba : ⟪u, a - b⟫ = -⟪u, b - a⟫ := by rw [← inner_neg_right, neg_sub]
  -- The heights at the ends of the two sides are zero.
  have ha0 : heightAboveSide a b u a = 0 := by coords
  have hb0 : heightAboveSide a b u b = 0 := by coords
  have hd0 : heightAboveSide d e u d = 0 := by coords
  have he0 : heightAboveSide d e u e = 0 := by coords
  -- Multiply with `σ ^ 2`, to have all heights with the factor `σ`.
  have rows : ∀ w v : ℝ³, 0 < det3 (b - a) w u * (σ * ⟪u, a - b⟫) * (σ * heightAboveSide d e u v) -
      det3 w (e - d) u * (σ * ⟪u, e - d⟫) * (σ * heightAboveSide a b u v) → 0 < -1 * slidingVelocity a b d e u w v :=
    fun w v hv => by
    refine pos_of_mul_pos_right (a := σ ^ 2) ?_ hσ2.le
    rw [hba] at hv; unfold slidingVelocity; linarith
  have s1 : det3 (b - a) (c - b) u = det3 (b - a) (c - a) u := by coords
  have s2 : det3 (b - a) (a - e) u = -det3 (b - a) (e - a) u := by coords
  have s3 : det3 (a - e) (e - d) u = -det3 (e - d) (a - d) u := by coords
  have s4 : det3 (d - c) (e - d) u = det3 (d - c) (e - c) u := by coords
  -- Coordinates on the screen, along `ab` and across it.
  set m := b - a with hm
  have hE : 0 < scr u m m := scr_self_pos (c := c - a) hbc.ne'
  have hAB : ∀ v : ℝ³, ⟪u, u⟫ * (σ * heightAboveSide a b u v) =
      scr u m m * (σ * ⟪u, v - b⟫) + σ * ⟪u, a - b⟫ * scr u m (v - b) := fun v => by
    rw [hba, mul_left_comm, height_eq', ← hm]; ring
  have hDE : ∀ v : ℝ³, scr u m m * (⟪u, u⟫ * (σ * heightAboveSide d e u v)) =
      (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, v - b⟫ + σ * ⟪u, b - d⟫) -
        σ * ⟪u, e - d⟫ * (scr u m (e - d) * (scr u m (v - b) - scr u m (d - b)) +
          ⟪u, u⟫ * det3 m (e - d) u * (det3 m (v - b) u - det3 m (d - b) u)) := fun v => by
    have h1 := scr_mul_scr u m (e - d) (e - d)
    have h2 := scr_mul_scr u m (e - d) (v - d)
    have h3 : scr u m (v - d) = scr u m (v - b) - scr u m (d - b) := by simp only [scr, inner_sub_right]; ring
    have h4 : det3 m (v - d) u = det3 m (v - b) u - det3 m (d - b) u := by coords
    have h5 : ⟪u, v - d⟫ = ⟪u, v - b⟫ + ⟪u, b - d⟫ := by simp only [inner_sub_right]; ring
    have h6 := height_eq d e u v
    rw [h3, h4] at h2
    linear_combination σ * scr u m m * h6 + σ * ⟪u, v - d⟫ * h1 - σ * ⟪u, e - d⟫ * h2 +
      σ * (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * h5
  have hsb : scr u m (b - b) = 0 := by rw [sub_self]; simp [scr]
  have hsa : scr u m (a - b) = -scr u m m := by rw [hm]; simp only [scr, inner_sub_right]; ring
  have hyb : det3 m (b - b) u = 0 := by coords
  have hya : det3 m (a - b) u = 0 := by rw [hm]; coords
  have hg : det3 m (e - d) u < 0 := by
    have : det3 m (e - d) u = -det3 (e - d) m u := by coords
    linarith
  have hyc : 0 < det3 m (c - b) u := by rw [s1]; exact hbc
  have hyd : 0 < det3 m (d - b) u := by
    have : det3 m (d - b) u = det3 m (d - a) u := by rw [hm]; coords
    rw [this]; exact hbd
  -- The conditions in these coordinates.
  have c1 := mul_pos hE (mul_pos hN hT3)
  rw [hDE, hsb, hyb, sub_self, inner_zero_right] at c1
  have c2 := mul_neg_of_pos_of_neg hE (mul_neg_of_pos_of_neg hN hKa)
  rw [hDE, hsa, hya] at c2
  have c1' : 0 < (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, b - d⟫) + σ * ⟪u, e - d⟫ *
      (scr u m (e - d) * scr u m (d - b) + ⟪u, u⟫ * det3 m (e - d) u * det3 m (d - b) u) := by linarith
  have hgx : scr u m (e - d) < 0 := by
    by_contra h0
    have g1 : 0 ≤ (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, a - b⟫) := by positivity
    have g2 := mul_nonneg (mul_pos hk hE).le (not_lt.1 h0)
    linarith
  have hcd' : 0 < -1 * slidingVelocity a b d e u (d - c) d := by
    refine rows _ _ ?_
    have r := row_cd_at_d hE hN hp hk hs hg hyd c1' (by linarith)
    have r1 : ⟪u, u⟫ * (σ * heightAboveSide a b u d) < 0 := by
      have : ⟪u, d - b⟫ = -⟪u, b - d⟫ := by rw [← inner_neg_right, neg_sub]
      rw [hAB, this]; linarith
    have r2 : σ * heightAboveSide a b u d < 0 := by
      by_contra h0
      linarith [mul_nonneg hN.le (not_lt.1 h0)]
    rw [hd0, mul_zero, mul_zero, zero_sub, s4]
    linarith [mul_pos (mul_pos hde hk) (neg_pos.2 r2)]
  have hdc : d - c = (d - b) - (c - b) := by abel
  have xdc : scr u m (d - c) = scr u m (d - b) - scr u m (c - b) := by rw [hdc]; simp only [scr, inner_sub_right]; ring
  have ydc : det3 m (d - c) u = det3 m (d - b) u - det3 m (c - b) u := by coords
  have hbc' : 0 < -1 * slidingVelocity a b d e u (c - b) c := by
    refine rows _ _ ?_
    have t : 0 < det3 m (d - c) u * (σ * ⟪u, a - b⟫) * (σ * heightAboveSide d e u c) -
        det3 (d - c) (e - d) u * (σ * ⟪u, e - d⟫) * (σ * heightAboveSide a b u c) := by
      linarith only [mul_pos hσ2 (sub_pos.2 hT1)]
    have q1 := planar u m (c - b) (d - c)
    have q2 := planar u m (d - c) (e - d)
    have q3 := planar u m (c - b) (e - d)
    have q0 : det3 (c - b) (d - c) u = det3 (c - b) (d - b) u := by coords
    rw [xdc, ydc] at q1 q2
    rw [q0] at q1
    rw [ydc] at t
    have eP := hAB c
    have eR := hDE c
    have hEN := mul_pos hE hN
    have r := row_bc_at_c hE hN hp hk hs hh hg hyc hgx c1' eP eR (by linarith only [q1, mul_pos hE hcd])
      (by rw [← q2, s4]; exact mul_pos hE hde)
      (by rw [← q2]; linarith only [mul_pos hEN t])
    rw [← q3] at r
    refine pos_of_mul_pos_right (a := scr u m m * ⟪u, u⟫) ?_ hEN.le
    linarith only [r]
  have hb' : 0 < -1 * slidingVelocity a b d e u (c - b) b := by
    refine rows _ _ ?_
    rw [hb0, mul_zero, mul_zero, sub_zero]
    exact mul_pos (mul_pos hyc hp) hT3
  have hc' : 0 < -1 * slidingVelocity a b d e u (d - c) c := by
    refine rows _ _ ?_
    linarith [mul_pos hσ2 (sub_pos.2 hT1)]
  have he' : 0 < -1 * slidingVelocity a b d e u (a - e) e := by
    refine rows _ _ ?_
    rw [he0, mul_zero, mul_zero, zero_sub, s3]
    linarith [mul_pos (mul_pos hda hk) hKD]
  have ha' : 0 < -1 * slidingVelocity a b d e u (a - e) a := by
    refine rows _ _ ?_
    rw [ha0, mul_zero, mul_zero, sub_zero, s2]
    linarith [mul_pos (mul_pos hbe hp) (neg_pos.2 hKa)]
  exact ⟨hg.ne, forall_five (fun h => absurd rfl h) (fun _ _ => ⟨hb', hbc'⟩) (fun _ _ => ⟨hc', hcd'⟩)
    (fun _ h => absurd rfl h) (fun _ _ => ⟨he', ha'⟩)⟩

theorem _root_.MinimalityExtra.fiveSidedShadowWithSlidingSidesIsFree : FiveSidedShadowWithSlidingSidesIsFree := by
  intro V a b c d e u σ ha hb hc hd he h1 h2 h3 h4 h5 h
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := id h
  -- The conditions imply that the five corners are different.
  have hab : a ≠ b := by rintro rfl; simp at hp
  have hbc : b ≠ c := by rintro rfl; simp at hh
  have hbd : b ≠ d := by rintro rfl; simp at hs
  have hde : d ≠ e := by rintro rfl; simp at hk
  have hbe : b ≠ e := by
    rintro rfl
    have : heightAboveSide d b u b = 0 := by coords
    rw [this, mul_zero] at hT3; exact hT3.false
  have hae : a ≠ e := by
    rintro rfl
    have : heightAboveSide a b u a = 0 := by coords
    rw [this, mul_zero] at hKD; exact hKD.false
  have inner_split : ∀ x y z : ℝ³, σ * ⟪u, x - z⟫ = σ * ⟪u, x - y⟫ + σ * ⟪u, y - z⟫ := fun x y z => by
    simp only [inner_sub_right]; ring
  have had : a ≠ d := by
    rintro rfl
    have := inner_split a b a
    rw [sub_self, inner_zero_right, mul_zero] at this; linarith
  have hcd : c ≠ d := by
    rintro rfl
    have := inner_split c b c
    rw [sub_self, inner_zero_right, mul_zero] at this; linarith
  have hce : c ≠ e := by
    rintro rfl
    have e1 : heightAboveSide d c u c = 0 := by coords
    have e2 : det3 (d - c) (c - d) u = 0 := by coords
    rw [e1, e2] at hT1; simp at hT1
  have hac : a ≠ c := by
    rintro rfl
    have e1 : heightAboveSide a b u a = 0 := by coords
    rw [e1, mul_zero] at hT1
    have e2 := h1 d hd had.symm hbd.symm
    have hσ : σ ≠ 0 := by rintro rfl; simp at hp
    have e3 := mul_pos (by positivity : 0 < σ ^ 2) hT1
    linarith [mul_pos (mul_pos e2 hp) (neg_pos.2 hKa)]
  exact shadowWithSlidingSidesIsFree V 5 (five a b c d e) u 0 3 (-1) (by norm_num) (forall_five ha hb hc hd he)
    (forall_five h1 h2 h3 h4 h5) (sidesCanSlide_of_five h (h1 c hc hac.symm hbc.symm)
    (h1 d hd had.symm hbd.symm) (h1 e he hae.symm hbe.symm) (h2 d hd hbd.symm hcd.symm) (h3 e he hce.symm hde.symm)
    (h4 a ha had hae))

/-- The conditions hold at all views next to a view where they hold. -/
theorem eventually_hasSlidingSides {a b c d e u : ℝ³} {σ : ℝ} (h : HasSlidingSides a b c d e u σ) (w : ℝ³) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, HasSlidingSides a b c d e (u + t • w) σ := by
  have cd : ∀ x y : ℝ³, Continuous fun t : ℝ => det3 x y (u + t • w) := fun x y => by
    have : ∀ t : ℝ, det3 x y (u + t • w) = det3 x y u + t * det3 x y w := fun t => by coords
    simp only [this]; fun_prop
  have ci : ∀ x : ℝ³, Continuous fun t : ℝ => ⟪u + t • w, x⟫ := fun x => by fun_prop
  have ch : ∀ x y z : ℝ³, Continuous fun t : ℝ => heightAboveSide x y (u + t • w) z := fun x y z => by
    have : ∀ t : ℝ, heightAboveSide x y (u + t • w) z = heightAboveSide x y u z + t * heightAboveSide x y w z :=
      fun t => by coords
    simp only [this]; fun_prop
  have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, f t < g t :=
    fun f g hf hg h0 => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h0)
  have h0 : HasSlidingSides a b c d e (u + (0 : ℝ) • w) σ := by rwa [zero_smul, add_zero]
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := h0
  have z : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have m := fun {f : ℝ → ℝ} (hf : Continuous f) => (continuous_const (y := σ)).mul hf
  filter_upwards [key _ _ z (cd _ _) hK, key _ _ z (m (ci _)) hp, key _ _ z (m (ci _)) hh, key _ _ z (m (ci _)) hs,
    key _ _ z (m (ci _)) hk, key _ _ z (m (ch _ _ _)) hT3, key _ _ (m (ch _ _ _)) z hKa, key _ _ z (m (ch _ _ _)) hKD,
    key _ _ (((cd _ _).mul (ci _)).mul (ch _ _ _)) (((cd _ _).mul (ci _)).mul (ch _ _ _)) hT1]
    with t t1 t2 t3 t4 t5 t6 t7 t8 t9
  exact ⟨t1, ⟨t2, t3, t4, t5⟩, t6, t7, t8, t9⟩

theorem _root_.MinimalityExtra.slidingSidesNextToAViewIsLocallyRupert : SlidingSidesNextToAViewIsLocallyRupert := by
  intro V a b c d e u w σ ha hb hc hd he hside h
  have side : ∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ᶠ t : ℝ in 𝓝[>] 0, IsStrictSide V s.1 s.2 (u + t • w) :=
    fun s hs => eventually_isStrictSide (hside s hs)
  simp only [List.forall_mem_cons] at side
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := side
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ :=
    (s1.and (s2.and (s3.and (s4.and (s5.and (eventually_hasSlidingSides h w)))))).exists
  exact (fiveSidedShadowWithSlidingSidesIsFree V a b c d e _ σ ha hb hc hd he t1 t2 t3 t4 t5 t6).2

theorem _root_.MinimalityExtra.slidingSideWithVerticesOverItIsLocallyRupert :
    SlidingSideWithVerticesOverItIsLocallyRupert := by
  intro V a b c d e u σ τ ha hb hc hd he h1 h2 h3 h4 h5 h
  refine slidingSidesNextToAViewIsLocallyRupert V a b c d e u (-τ • cross (b - a) u) σ ha hb hc hd he ?_ h
  simp only [List.forall_mem_cons]
  refine ⟨fun v hv va vb => ?_, fun v hv x y => Or.inl (h2 v hv x y), fun v hv x y => Or.inl (h3 v hv x y),
    fun v hv x y => Or.inl (h4 v hv x y), fun v hv x y => Or.inl (h5 v hv x y), by simp⟩
  rcases h1 v hv va vb with h6 | ⟨t, ht, α, β, -, -, hαβ, hv'⟩
  · exact Or.inl h6
  · have hv2 : v - a = β • (b - a) - t • u := by
      have : v = α • a + β • b - t • u := by rw [hv']; abel
      rw [this, show α = 1 - β by linarith]; module
    refine Or.inr ⟨by simp only [hv2]; coords, ?_⟩
    have e1 : det3 (b - a) (v - a) (-τ • cross (b - a) u) = τ * t * ⟪cross (b - a) u, cross (b - a) u⟫ := by
      rw [hv2]; coords
    refine lt_of_lt_of_eq (mul_pos ht (real_inner_self_pos.2 fun h0 => h.1.ne' ?_)) e1.symm
    have : det3 (e - d) (b - a) u = ⟪cross (b - a) u, e - d⟫ := by coords
    rw [this, h0, inner_zero_left]

end MinimalityExtra.SlidingSides
