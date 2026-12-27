module

public import MinimalityExtra.TwistedSeptopert

/-!
# Twisted solids: both ends of the edge on the rim

This file continues `TwistedSeptopert`, with the same view along `A₂ A₃`. There `B₂ A₁` was less steep than `A O`, or the angle at `O` was
obtuse. Here are two more cases, both with `p + q < 3 / 2`: the sides `B₁ A` and `B₂ A₁` of the shadow meet when they are continued upwards.

* `B₂ A₁` is steeper than `A O` (`Shadow.split`). A tilt puts both `A₂` and `A₃` on the rim. The high points move in a direction
  between those of `B₂ A₁` and `B₁ A`, and a small turn about a point below the solid to the right moves `O`, `A₁` and the edge `A₂ A₃` inward.
* `B₂ A₁` and `A O` are parallel, and the angle at `O` is acute (`Shadow.near`). The high points move almost along these two sides, and a small
  turn in the other direction moves the corners inward.

In both cases the turn is a turn of the exact view (`Shadow.of_turn_about`); it is not small compared with the tilt.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

@[expose] public section

namespace MinimalityExtra.TwistedSeptopert

namespace Shadow

variable {V : Finset ℝ³} {c e f d : ℝ³} {l h k p q m E D₁ D₂ D₃ : ℝ}

/-- A motion for this shadow. The tilt is in the direction `(1, s)`, a point of depth `D` moves by `D (1, μ)`, and there is a turn with
speed `ρ`, of any sign, about the point `(a, b)` of the plane. The tilt only decides which of `A₂`, `A₃` is on the rim. -/
theorem of_turn_about (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {s μ ρ a b : ℝ} (hs : 0 < s)
    (hO : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → -1 / 2 * x + -h * z ≤ 0 → 1 * x + -h * z ≤ 0 →
      ρ * (b - h) * x + ρ * (-a) * z < 0)
    (hA₁ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → -1 * x + h * z ≤ 0 → (q - 1) * x + -k * z ≤ 0 →
      ρ * b * x + ρ * (1 - a) * z < 0)
    (hA₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 →
      x + s * z < 0 ∨ (-E + ρ * b) * x + (-E * μ - ρ * (1 / 2 + a)) * z < 0)
    (hA₃ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 →
      0 < x + s * z ∨ (E + ρ * b) * x + (E * μ - ρ * (1 / 2 + a)) * z < 0)
    (hB₁ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (p + q) * x + 0 * z ≤ 0 → (p - 1 / 2) * x + k * z ≤ 0 →
      (D₁ + ρ * (k + b)) * x + (D₁ * μ - ρ * (p + a)) * z < 0)
    (hB₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 - q) * x + k * z ≤ 0 → -(p + q) * x + 0 * z ≤ 0 →
      (D₂ + ρ * (k + b)) * x + (D₂ * μ + ρ * (q - a)) * z < 0) :
    HasInwardMotion V := by
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 S.hd
  have hg : 0 < ⟪d, d⟫ / ⟪e, e⟫ := div_pos hD S.ee
  refine hasInwardMotion_of_turn (o := pt c e f d a 0 b) (d := d) (u := (1 / ⟪d, d⟫) • (e + μ • f))
    (v := (⟪d, d⟫ / ⟪e, e⟫) • (e + s • f)) (t := 0) (ρ := ρ / l) S.hd S.hO S.hA₁ S.hA₃ S.hdet
    fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  have hne := S.ne hn hnd
  have iu : ⟪n, (1 / ⟪d, d⟫) • (e + μ • f)⟫ = 1 / ⟪d, d⟫ * (⟪n, e⟫ + μ * ⟪n, f⟫) := by
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
  have iv : ⟪n, (⟪d, d⟫ / ⟪e, e⟫) • (e + s • f)⟫ = ⟪d, d⟫ / ⟪e, e⟫ * (⟪n, e⟫ + s * ⟪n, f⟫) := by
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
  -- the velocity of a point
  have vel : ∀ X D Z : ℝ, ⟪pt c e f d X D Z - pt c e f d a 0 b, d⟫ * ⟪n, (1 / ⟪d, d⟫) • (e + μ • f)⟫ +
      ρ / l * ⟪n, Minimality.cross d (pt c e f d X D Z - pt c e f d a 0 b)⟫ =
      (D - ρ * (Z - b)) * ⟪n, e⟫ + (D * μ + ρ * (X - a)) * ⟪n, f⟫ := by
    intro X D Z
    rw [iu, pt_sub, S.depth, S.inner_turn]
    field_simp
    ring
  rcases S.corners hnd hx hmax hne with ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ |
    ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩
  · right; left; rw [vel]; linarith [hO _ _ hne k1 k2]
  · right; left; rw [vel]; linarith [hA₁ _ _ hne k1 k2]
  · rcases hA₂ _ _ hne k1 k2 with H | H
    · left
      refine ⟨_, subset_convexHull ℝ _ S.hA₃, 2 * E, by unfold pt; module, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith only [S.E0]) (mul_neg_of_pos_of_neg hg H)
    · right; left; rw [vel]; linarith only [H]
  · rcases hA₃ _ _ hne k1 k2 with H | H
    · left
      refine ⟨_, subset_convexHull ℝ _ S.hA₂, -(2 * E), by unfold pt; module, ?_⟩
      rw [iv]
      exact mul_neg_of_neg_of_pos (by linarith only [S.E0]) (mul_pos hg H)
    · right; left; rw [vel]; linarith only [H]
  · right; left; rw [vel]; linarith [hB₁ _ _ hne k1 k2]
  · right; left; rw [vel]; linarith [hB₂ _ _ hne k1 k2]
  · left
    obtain ⟨y, hy, r, hr, e1⟩ := S.hideB₃
    refine ⟨y, hy, r, e1, ?_⟩
    rw [iv, k1, zero_add]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hg (mul_neg_of_pos_of_neg hs k2))

/-- The side `B₂ A₁` is steeper than `A O`, and less steep than `B₁ A`. There is no condition on the angle at `O`. The turn is about the point
`(κ w + 1 / 2, -w)`, where `κ` is the slope of `B₂ A₁`: this is a point on the right of the line `B₂ A₁` below `A₁`, and `w` is so
large that the turn moves `O` to the inner side of `A O`. -/
theorem split (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (hT : 2 * h * (1 - q) < k) (hP : p + q < 3 / 2) :
    HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have q1 := sub_pos.2 S.q1
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  obtain ⟨κ, hκ⟩ : ∃ κ, k = κ * (1 - q) := ⟨k / (1 - q), by field_simp⟩
  have κ1 : 2 * h < κ := by
    by_contra hc
    push Not at hc
    linarith [mul_le_mul_of_nonneg_right hc q1.le]
  have κ0 : 0 < κ := by linarith
  obtain ⟨w, w0, hw⟩ : ∃ w, 0 < w ∧ κ * w = 2 * h ^ 2 + 1 + 2 * (h * w) := by
    have := sub_pos.2 κ1
    refine ⟨(2 * h ^ 2 + 1) / (κ - 2 * h), by positivity, ?_⟩
    field_simp
    ring
  have hw0 := mul_pos h0 w0
  have hh0 := mul_pos h0 h0
  -- the direction of the high points
  have b1 := eventually_pos (F := fun t => 1 - t * w) (by fun_prop) (by simp)
  have b2 := eventually_pos (F := fun t => (1 / 2 - p) * (κ + t) + k) (by fun_prop)
    (by have := mul_pos κ0 (sub_pos.2 hP); simp only [add_zero]; rw [hκ]; linarith)
  obtain ⟨t, ⟨b1, b2⟩, t0⟩ := ((b1.and b2).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace t0 : 0 < t := t0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = κ + t := ⟨_, rfl⟩
  rw [← hμ] at b2
  have μ1 : κ < μ := by linarith only [t0, hμ]
  have μw : μ * w < κ * w + 1 := by rw [hμ]; linarith only [b1]
  have m1 : k < μ * (1 - q) := by rw [hκ]; exact mul_lt_mul_of_pos_right μ1 q1
  have m0 : 0 < μ := by linarith only [h0, κ1, t0, hμ]
  clear b1 t0 hμ t
  obtain ⟨a, ha⟩ : ∃ a, a = κ * w + 1 / 2 := ⟨_, rfl⟩
  -- the speed of the turn
  have a1 := eventually_pos (F := fun t => (1 / 2 - p) * (E * μ - t * (1 / 2 + a)) + k * (E + t * -w)) (by fun_prop)
    (by have := mul_pos E0 b2; simp only [zero_mul, add_zero, sub_zero]; linarith only [this])
  have a2 := eventually_pos (F := fun t => D₁ * μ - t * (p + a)) (by fun_prop) (by simp; positivity)
  have a3 := eventually_pos (F := fun t => (D₁ + t * (k + -w)) * k - (D₁ * μ - t * (p + a)) * (p - 1 / 2))
    (by fun_prop) (by have := mul_pos D₁0 b2; simp only [add_zero, sub_zero, zero_mul]; linarith)
  have a4 := eventually_pos (F := fun t => (1 - q) * (D₂ * μ + t * (q - a)) - k * (D₂ + t * (k + -w)))
    (by fun_prop) (by have := mul_pos D₂0 (sub_pos.2 m1); simp only [add_zero, zero_mul]; linarith)
  have a5 := eventually_pos (F := fun t => D₂ * μ + t * (q - a)) (by fun_prop) (by simp; positivity)
  obtain ⟨t, ⟨a1, a2, a3, a4, a5⟩, t0⟩ := ((a1.and (a2.and (a3.and (a4.and a5)))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace t0 : 0 < t := t0
  have r1 : 0 < t * (1 / 2 + a - μ * w) := mul_pos t0 (by linarith only [μw, ha])
  have r2 : 0 < t * (a / 2 - h * (h + w)) := mul_pos t0 (by linarith only [hw, ha])
  have r3 : 0 < t * (a - 1 + h * w) := mul_pos t0 (by linarith only [hw, hw0, hh0, ha])
  have r4 : 0 < t * (w * k - (a - 1) * (1 - q)) := mul_pos t0 (by
    have : w * k - (a - 1) * (1 - q) = (1 - q) / 2 := by rw [ha, hκ]; ring
    linarith only [q1, this])
  have r5 : 0 < t * a := mul_pos t0 (by linarith only [hw, hw0, hh0, ha])
  have r6 := mul_pos t0 hw0
  have r7 := mul_pos t0 hh0
  have r8 := mul_pos E0 (sub_pos.2 (κ1.trans μ1))
  refine S.of_turn_about (s := μ) (μ := μ) (ρ := t) (a := a) (b := -w) m0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [r2]) (by linarith only [r2, r6, r7]) (by linarith only [h0])
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [r3]) (by linarith only [r4]) (by linarith only [k0, mul_pos h0 q1])
  · intro x z hne h1 h2
    rcases lt_or_ge (x + μ * z) 0 with H | H
    · exact Or.inl H
    · exact Or.inr (neg_of_cone (a₁ := -1) (a₂ := -μ) hne (by linarith only [H]) h2 (by linarith only [r1])
        (by linarith only [t0, r2, r7, r8]) (by linarith only [κ1, μ1]))
  · intro x z hne h1 h2
    rcases lt_or_ge 0 (x + μ * z) with H | H
    · exact Or.inl H
    · exact Or.inr (neg_of_cone (b₁ := 1) (b₂ := μ) hne h1 (by linarith only [H]) (by linarith only [a1]) (by linarith only [r1])
        (by linarith only [b2]))
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [mul_pos pq a2]) (by linarith only [a3]) (by linarith only [mul_pos pq k0])
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [a4]) (by linarith only [mul_pos pq a5]) (by linarith only [mul_pos pq k0])

/-- The sides `B₂ A₁` and `A O` are parallel, and the angle at `O` is acute. The turn is about the point `(1 / 2 - h ^ 2, h)`, which is at the height
of `O` on the left of it. The condition `hD` says for the solids with a third turn that `p + q < 3 / 2`. -/
theorem near (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (hh : 1 < 2 * h ^ 2) (hN : k = 2 * h * (1 - q))
    (hD : D₂ < 2 * E * (1 - q)) : HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have q1 := sub_pos.2 S.q1
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  have hh0 := mul_pos h0 h0
  have w := S.slope (a := 2 * h) (by positivity) le_rfl
  have w' := S.slope (a := h) h0 (by linarith)
  have cA : 0 < (1 / 2 - p) * h - -k * (1 / 2) := by linarith [S.face]
  obtain ⟨β, β1, β2⟩ : ∃ β, (1 + h ^ 2) / E < β ∧ β < (1 / 2 + h ^ 2 - q + 2 * h * k) / D₂ := by
    refine exists_between ?_
    rw [div_lt_div_iff₀ E0 D₂0]
    have i1 := mul_lt_mul_of_pos_left hD (show 0 < 1 + h ^ 2 by positivity)
    have i2 := mul_pos E0 (mul_pos q1 (sub_pos.2 hh))
    have i3 := mul_pos E0 (sub_pos.2 hh)
    rw [hN]
    linarith only [i1, i2, i3]
  rw [div_lt_iff₀ E0] at β1
  rw [lt_div_iff₀ D₂0] at β2
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / 2 - h ^ 2 := ⟨_, rfl⟩
  have a1 := eventually_pos (F := fun t => (1 / 2 - p) * (E * (2 * h - β * t) - -t * (1 / 2 + a)) + k * (E + -t * h))
    (by fun_prop) (by have := mul_pos E0 w; simp only [mul_zero, neg_zero, zero_mul, add_zero, sub_zero]; linarith only [this])
  have a2 := eventually_pos (F := fun t => D₁ * (2 * h - β * t) - -t * (p + a)) (by fun_prop) (by simp; positivity)
  have a3 := eventually_pos (F := fun t => (D₁ + -t * (k + h)) * k - (D₁ * (2 * h - β * t) - -t * (p + a)) * (p - 1 / 2))
    (by fun_prop)
    (by have := mul_pos D₁0 w; simp only [mul_zero, neg_zero, add_zero, sub_zero, zero_mul]; linarith only [this])
  have a5 := eventually_pos (F := fun t => D₂ * (2 * h - β * t) + -t * (q - a)) (by fun_prop) (by simp; positivity)
  obtain ⟨t, ⟨a1, a2, a3, a5⟩, t0⟩ := ((a1.and (a2.and (a3.and a5))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace t0 : 0 < t := t0
  have r1 : 0 < t * -a := mul_pos t0 (by linarith only [hh, ha])
  have r2 : 0 < t * (1 - a + h * h) := mul_pos t0 (by linarith only [hh, ha])
  have r3 : 0 < t * (h * k - (1 - a) * (1 - q)) := mul_pos t0 (by
    have : h * k - (1 - a) * (1 - q) = (1 - q) * (h ^ 2 - 1 / 2) := by rw [ha, hN]; ring
    rw [this]
    exact mul_pos q1 (by linarith only [hh]))
  have r4 : 0 < t * (β * E - (1 + h ^ 2)) := mul_pos t0 (by linarith only [β1])
  have r5 : 0 < (1 - q) * (t * (1 / 2 + h ^ 2 - q + 2 * h * k - β * D₂)) := mul_pos q1 (mul_pos t0 (by linarith only [β2]))
  refine S.of_turn_about (s := h) (μ := 2 * h - β * t) (ρ := -t) (a := a) (b := h) h0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [r1]) (by linarith only [r1]) (by linarith only [h0])
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [r2]) (by linarith only [r3]) (by linarith only [hN, k0])
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := h) hne h1 h2 (by linarith only [k0, cA]) (by linarith only [h0]) cA
    left; linarith only [this]
  · intro x z hne h1 h2
    exact Or.inr (neg_of_cone hne h1 h2 (by linarith only [a1]) (by rw [ha]; linarith only [r4]) cA)
  · intro x z hne h1 h2
    exact neg_of_cone hne h1 h2 (by linarith only [mul_pos pq a2]) (by linarith only [a3]) (by linarith only [mul_pos pq k0])
  · intro x z hne h1 h2
    refine neg_of_cone hne h1 h2 ?_ (by linarith only [mul_pos pq a5]) (by linarith only [mul_pos pq k0])
    have : (1 - q) * (D₂ * (2 * h - β * t) + -t * (q - a)) - k * (D₂ + -t * (k + h)) =
        (1 - q) * (t * (1 / 2 + h ^ 2 - q + 2 * h * k - β * D₂)) := by
      rw [ha, hN]; ring
    rw [this]; exact r5

end Shadow

/-! ### All solids of this kind, without a condition on `q` -/

/-- The conditions of `Shadow` without `q < 1`. So `B₂` can be on the right of `A₁` in the shadow. -/
structure Level (V : Finset ℝ³) (c e f d : ℝ³) (l h k p q m E D₁ D₂ D₃ : ℝ) : Prop where
  he : Minimality.cross d e = l • f
  hf : Minimality.cross d f = (-l) • e
  hl : l ≠ 0
  he0 : e ≠ 0
  hO : pt c e f d 0 0 h ∈ V
  hA₁ : pt c e f d 1 0 0 ∈ V
  hA₂ : pt c e f d (-1 / 2) (-E) 0 ∈ V
  hA₃ : pt c e f d (-1 / 2) E 0 ∈ V
  hB₁ : pt c e f d (-p) D₁ (-k) ∈ V
  hB₂ : pt c e f d q D₂ (-k) ∈ V
  cover : ∀ x ∈ V, x = pt c e f d 0 0 h ∨ x = pt c e f d 1 0 0 ∨ x = pt c e f d (-1 / 2) (-E) 0 ∨
    x = pt c e f d (-1 / 2) E 0 ∨ x = pt c e f d (-p) D₁ (-k) ∨ x = pt c e f d q D₂ (-k) ∨
    x = pt c e f d m (-D₃) (-k)
  h0 : 0 < h
  k0 : 0 < k
  E0 : 0 < E
  D₁0 : 0 < D₁
  D₂0 : 0 < D₂
  D₃0 : 0 < D₃
  pm : -p < m
  mq : m < q
  face : 2 * h * p < h + k

theorem Level.toShadow {V : Finset ℝ³} {c e f d : ℝ³} {l h k p q m E D₁ D₂ D₃ : ℝ}
    (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hq : q < 1) : Shadow V c e f d l h k p q m E D₁ D₂ D₃ :=
  { S with q1 := hq }

/-- The view along `A₂ A₃` of the solid with the angle given by `C = cos |ψ|` and `s = sin |ψ|`. -/
def TwistedLevel (V : Finset ℝ³) (d : ℝ³) (δ r h k C s : ℝ) : Prop :=
  Level V 0 !₂[1, 0, 0] !₂[0, 0, 1] d δ h k (r * C) (r * (C / 2 + √3 / 2 * s)) (r * (C / 2 - √3 / 2 * s))
    (√3 / 2) (r * s) (r * (√3 / 2 * C - 1 / 2 * s)) (r * (√3 / 2 * C + 1 / 2 * s))

/-- The solid with the angle given by `C = cos φ` and `s = sin φ`, and `δ` for the two mirror images. -/
theorem twistedLevel_aux {V : Finset ℝ³} {r h k C s δ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hδ : δ = 1 ∨ δ = -1)
    (hS : 0 < s) (hS' : 0 < √3 / 2 * C - 1 / 2 * s) (hface : 2 * h * (r * C) < h + k)
    (hV : ∀ x : ℝ³, x ∈ V ↔
      x = !₂[0, 0, h] ∨ x = !₂[1, 0, 0] ∨ x = !₂[-1 / 2, √3 / 2, 0] ∨ x = !₂[-1 / 2, -(√3 / 2), 0] ∨
      x = !₂[-(r * C), -(r * (δ * s)), -k] ∨
      x = !₂[r * (C / 2 + √3 / 2 * (δ * s)), r * (δ * s / 2 - √3 / 2 * C), -k] ∨
      x = !₂[r * (C / 2 - √3 / 2 * (δ * s)), r * (δ * s / 2 + √3 / 2 * C), -k]) :
    TwistedLevel V !₂[0, -δ, 0] δ r h k C s := by
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √3 := by positivity
  have δ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  set d : ℝ³ := !₂[0, -δ, 0] with hd
  have key : ∀ {x y z X D Z : ℝ}, x = X → -δ * y = D → z = Z →
      (!₂[x, y, z] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d X D Z := by
    rintro x y z _ _ _ rfl rfl rfl
    ext i; fin_cases i <;> simp [pt, hd]
    linear_combination (-y) * δ2
  have hC : √3 * s < 3 * C := by nlinarith only [hS, hS', r3, r0]
  have hrs := mul_pos hr hS
  have hrC := mul_pos hr (sub_pos.2 hC)
  have hrS := mul_pos hr hS'
  have hrs' := mul_pos r0 hrs
  have hrC' := mul_pos r0 (show 0 < r * C by linarith only [hrC, hrs'])
  -- the points in the frame
  have pO : (!₂[0, 0, h] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d 0 0 h := key rfl (by ring) rfl
  have pA₁ : (!₂[1, 0, 0] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d 1 0 0 := key rfl (by ring) rfl
  have pB₁ : (!₂[-(r * C), -(r * (δ * s)), -k] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (-(r * C)) (r * s) (-k) :=
    key rfl (by linear_combination (r * s) * δ2) rfl
  have pA : ((!₂[-1 / 2, √3 / 2, 0] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (-1 / 2) (-(√3 / 2)) 0 ∧
        (!₂[-1 / 2, -(√3 / 2), 0] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (-1 / 2) (√3 / 2) 0) ∨
      ((!₂[-1 / 2, -(√3 / 2), 0] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (-1 / 2) (-(√3 / 2)) 0 ∧
        (!₂[-1 / 2, √3 / 2, 0] : ℝ³) = pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (-1 / 2) (√3 / 2) 0) := by
    rcases hδ with rfl | rfl
    · left; exact ⟨key rfl (by ring) rfl, key rfl (by ring) rfl⟩
    · right; exact ⟨key rfl (by ring) rfl, key rfl (by ring) rfl⟩
  set Q := pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (r * (C / 2 + √3 / 2 * s)) (r * (√3 / 2 * C - 1 / 2 * s)) (-k) with hQ
  set R := pt 0 !₂[1, 0, 0] !₂[0, 0, 1] d (r * (C / 2 - √3 / 2 * s)) (-(r * (√3 / 2 * C + 1 / 2 * s))) (-k) with hR
  have pB : ((!₂[r * (C / 2 + √3 / 2 * (δ * s)), r * (δ * s / 2 - √3 / 2 * C), -k] : ℝ³) = Q ∧
        (!₂[r * (C / 2 - √3 / 2 * (δ * s)), r * (δ * s / 2 + √3 / 2 * C), -k] : ℝ³) = R) ∨
      ((!₂[r * (C / 2 - √3 / 2 * (δ * s)), r * (δ * s / 2 + √3 / 2 * C), -k] : ℝ³) = Q ∧
        (!₂[r * (C / 2 + √3 / 2 * (δ * s)), r * (δ * s / 2 - √3 / 2 * C), -k] : ℝ³) = R) := by
    rcases hδ with rfl | rfl
    · left; exact ⟨key (by ring) (by ring) rfl, key (by ring) (by ring) rfl⟩
    · right; exact ⟨key (by ring) (by ring) rfl, key (by ring) (by ring) rfl⟩
  exact (show Level _ 0 !₂[1, 0, 0] !₂[0, 0, 1] d δ h k (r * C) (r * (C / 2 + √3 / 2 * s)) (r * (C / 2 - √3 / 2 * s))
      (√3 / 2) (r * s) (r * (√3 / 2 * C - 1 / 2 * s)) (r * (√3 / 2 * C + 1 / 2 * s)) from
    { he := by ext i; fin_cases i <;> simp [Minimality.cross, hd]
      hf := by ext i; fin_cases i <;> simp [Minimality.cross, hd]
      hl := by rcases hδ with rfl | rfl <;> norm_num
      he0 := fun h0 => by have := congrArg (fun v : ℝ³ => v 0) h0; simp at this
      hO := by rw [hV, ← pO]; simp
      hA₁ := by rw [hV, ← pA₁]; simp
      hA₂ := by rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [hV, ← u1] <;> simp
      hA₃ := by rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [hV, ← u2] <;> simp
      hB₁ := by rw [hV, ← pB₁]; simp
      hB₂ := by rw [← hQ]; rcases pB with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [hV, ← u1] <;> simp
      cover := by
        intro x hx
        rw [hV, pA₁, pO, pB₁] at hx
        rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases pB with ⟨u3, u4⟩ | ⟨u3, u4⟩ <;> rw [u1, u2, u3, u4] at hx
        exacts [hx, swapB hx, swapA hx, swapA (swapB hx)]
      h0 := h0
      k0 := k0
      E0 := by positivity
      D₁0 := hrs
      D₂0 := hrS
      D₃0 := by linarith only [hrs, hrS]
      pm := by linarith only [hrC]
      mq := by linarith only [hrs']
      face := hface })

/-- The solids of `TwistedSeptopertIsLocallyRupert`, in the coordinates of the view. -/
theorem exists_twistedLevel {r h k ψ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hψ : 0 < |ψ|)
    (hψ' : |ψ| < Real.pi / 3) (hface : 2 * h * (r * Real.cos ψ) < h + k) :
    ∃ (d : ℝ³) (δ : ℝ), TwistedLevel (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k])) d δ r h k (Real.cos |ψ|) (Real.sin |ψ|) := by
  have hpi := Real.pi_pos
  obtain ⟨δ, φ, hδ, rfl, hφ, hφ0, hφ1⟩ : ∃ δ φ : ℝ, (δ = 1 ∨ δ = -1) ∧ ψ = δ * φ ∧ |ψ| = φ ∧ 0 < φ ∧ φ < Real.pi / 3 := by
    rcases le_total 0 ψ with h | h
    · exact ⟨1, ψ, Or.inl rfl, by ring, abs_of_nonneg h, by rwa [abs_of_nonneg h] at hψ, by rwa [abs_of_nonneg h] at hψ'⟩
    · exact ⟨-1, -ψ, Or.inr rfl, by ring, abs_of_nonpos h, by rwa [abs_of_nonpos h] at hψ,
        by rwa [abs_of_nonpos h] at hψ'⟩
  rw [hφ]
  have c1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  have s2 : Real.sin (2 * Real.pi * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have cδ : Real.cos (δ * φ) = Real.cos φ := by rcases hδ with rfl | rfl <;> simp
  have sδ : Real.sin (δ * φ) = δ * Real.sin φ := by rcases hδ with rfl | rfl <;> simp
  have hS : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith only [hψ, hψ', hφ])
  have hS' : 0 < Real.sin (Real.pi / 3 - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hψ', hφ]) (by linarith only [hψ, hψ', hφ])
  rw [cδ] at hface
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hS'
  have hV : ∀ x : ℝ³, x ∈ (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + δ * φ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + δ * φ + 2 * Real.pi * j / 3), -k]) : Finset ℝ³) ↔
      x = !₂[0, 0, h] ∨ x = !₂[1, 0, 0] ∨ x = !₂[-1 / 2, √3 / 2, 0] ∨ x = !₂[-1 / 2, -(√3 / 2), 0] ∨
      x = !₂[-(r * Real.cos φ), -(r * (δ * Real.sin φ)), -k] ∨
      x = !₂[r * (Real.cos φ / 2 + √3 / 2 * (δ * Real.sin φ)), r * (δ * Real.sin φ / 2 - √3 / 2 * Real.cos φ), -k] ∨
      x = !₂[r * (Real.cos φ / 2 - √3 / 2 * (δ * Real.sin φ)), r * (δ * Real.sin φ / 2 + √3 / 2 * Real.cos φ), -k] := by
    intro x
    have b0 : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' → (!₂[a, b, c] : ℝ³) = !₂[a', b', c'] := by
      rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    have t0 : (!₂[Real.cos (2 * Real.pi * ((0 : Fin 3) : ℕ) / 3), Real.sin (2 * Real.pi * ((0 : Fin 3) : ℕ) / 3), 0] : ℝ³) =
        !₂[1, 0, 0] := by simp
    have t1 : (!₂[Real.cos (2 * Real.pi * ((1 : Fin 3) : ℕ) / 3), Real.sin (2 * Real.pi * ((1 : Fin 3) : ℕ) / 3), 0] : ℝ³) =
        !₂[-1 / 2, √3 / 2, 0] := by
      refine b0 _ _ _ _ _ _ ?_ ?_ rfl <;> simp only [Fin.val_one, Nat.cast_one, mul_one, c1, s1]
    have t2 : (!₂[Real.cos (2 * Real.pi * ((2 : Fin 3) : ℕ) / 3), Real.sin (2 * Real.pi * ((2 : Fin 3) : ℕ) / 3), 0] : ℝ³) =
        !₂[-1 / 2, -(√3 / 2), 0] := by
      refine b0 _ _ _ _ _ _ ?_ ?_ rfl <;> simp only [Fin.val_two, Nat.cast_ofNat, c2, s2]
    have t3 : (!₂[r * Real.cos (Real.pi + δ * φ + 2 * Real.pi * ((0 : Fin 3) : ℕ) / 3),
        r * Real.sin (Real.pi + δ * φ + 2 * Real.pi * ((0 : Fin 3) : ℕ) / 3), -k] : ℝ³) =
        !₂[-(r * Real.cos φ), -(r * (δ * Real.sin φ)), -k] := by
      refine b0 _ _ _ _ _ _ ?_ ?_ rfl <;>
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, Real.cos_add, Real.sin_add, Real.cos_pi,
          Real.sin_pi, cδ, sδ] <;> ring
    have t4 : (!₂[r * Real.cos (Real.pi + δ * φ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3),
        r * Real.sin (Real.pi + δ * φ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3), -k] : ℝ³) =
        !₂[r * (Real.cos φ / 2 + √3 / 2 * (δ * Real.sin φ)), r * (δ * Real.sin φ / 2 - √3 / 2 * Real.cos φ), -k] := by
      refine b0 _ _ _ _ _ _ ?_ ?_ rfl <;>
        simp only [Fin.val_one, Nat.cast_one, mul_one, Real.cos_add, Real.sin_add, Real.cos_pi,
          Real.sin_pi, cδ, sδ, c1, s1] <;> ring
    have t5 : (!₂[r * Real.cos (Real.pi + δ * φ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3),
        r * Real.sin (Real.pi + δ * φ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3), -k] : ℝ³) =
        !₂[r * (Real.cos φ / 2 - √3 / 2 * (δ * Real.sin φ)), r * (δ * Real.sin φ / 2 + √3 / 2 * Real.cos φ), -k] := by
      refine b0 _ _ _ _ _ _ ?_ ?_ rfl <;>
        simp only [Fin.val_two, Nat.cast_ofNat, Real.cos_add, Real.sin_add, Real.cos_pi,
          Real.sin_pi, cδ, sδ, c2, s2] <;> ring
    rw [show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
    simp only [image_insert, image_singleton, t0, t1, t2, t3, t4, t5, mem_union, mem_insert, mem_singleton]
    clear * - hδ; tauto
  exact ⟨_, δ, twistedLevel_aux hr h0 k0 hδ hS hS' hface hV⟩

/-- The depth of `B₂`, if the sides `B₁ A` and `B₂ A₁` meet when they are continued upwards. -/
theorem depth_lt {r C s : ℝ} (hP : r * (√3 / 2 * C + 1 / 2 * s) < √3 / 2) :
    r * (√3 / 2 * C - 1 / 2 * s) < 2 * (√3 / 2) * (1 - r * (C / 2 + √3 / 2 * s)) := by
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination 2 * hP + (r * s / 2) * r3

/-- `A₁` is always a corner of this shadow: The condition `face` implies that it is outside of the line `O B₂`. -/
theorem TwistedLevel.corner {V : Finset ℝ³} {d : ℝ³} {δ r h k C s : ℝ} (S : TwistedLevel V d δ r h k C s)
    (hr : 0 < r) (hS' : 0 < √3 / 2 * C - 1 / 2 * s) : h * (r * (C / 2 + √3 / 2 * s)) < h + k := by
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < h := S.h0
  have hf : 2 * h * (r * C) < h + k := S.face
  have := mul_pos (show 0 < √3 by positivity) (mul_pos h0 (mul_pos hr hS'))
  linear_combination hf + this + (h * r * C / 2) * r3

/-- **The remaining case at a right angle.** `B₂ A₁` and `A O` are parallel, and the angle at `O` is a right angle. -/
def RightCase : Prop :=
  ∀ (V : Finset ℝ³) (d : ℝ³) (δ r h k C s : ℝ), 0 < r → 0 < s → 0 < √3 / 2 * C - 1 / 2 * s → C ^ 2 + s ^ 2 = 1 →
    2 * h ^ 2 = 1 → k = 2 * h * (1 - r * (C / 2 + √3 / 2 * s)) →
    r * (√3 / 2 * C - 1 / 2 * s) < 2 * (√3 / 2) * (1 - r * (C / 2 + √3 / 2 * s)) →
    TwistedLevel V d δ r h k C s → HasInwardMotion V

/-- **The remaining case of a wide base.** The sides `B₁ A` and `B₂ A₁` are parallel, or they meet when they are continued
downwards. The last two inequalities follow from the others (`TwistedLevel.corner`). -/
def WideCase : Prop :=
  ∀ (V : Finset ℝ³) (d : ℝ³) (δ r h k C s : ℝ), 0 < r → 0 < s → 0 < √3 / 2 * C - 1 / 2 * s → C ^ 2 + s ^ 2 = 1 →
    2 * h * (1 - r * (C / 2 + √3 / 2 * s)) ≤ k → 3 / 2 ≤ r * C + r * (C / 2 + √3 / 2 * s) →
    1 / 2 < r * C → h * (r * (C / 2 + √3 / 2 * s) - 1) < k →
    TwistedLevel V d δ r h k C s → HasInwardMotion V

/-- All cases that do not need `RightCase` and `WideCase`. -/
theorem TwistedLevel.hasInwardMotion {V : Finset ℝ³} {d : ℝ³} {δ r h k C s : ℝ} (S : TwistedLevel V d δ r h k C s)
    (hr : 0 < r) (hS' : 0 < √3 / 2 * C - 1 / 2 * s)
    (hc : k < 2 * h * (1 - r * (C / 2 + √3 / 2 * s)) ∨ (r * (√3 / 2 * C + 1 / 2 * s) < √3 / 2 ∧
      (2 * h ^ 2 ≠ 1 ∨ k ≠ 2 * h * (1 - r * (C / 2 + √3 / 2 * s))))) : HasInwardMotion V := by
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √3 := by positivity
  have h0 : 0 < h := S.h0
  have k0 : 0 < k := S.k0
  rcases hc with hT | ⟨hP, hc⟩
  · refine (S.toShadow ?_).hasInwardMotion (Or.inl hT)
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg h0.le (sub_nonneg.2 hcon)]
  · have e1 : r * C + r * (C / 2 + √3 / 2 * s) = √3 * (r * (√3 / 2 * C + 1 / 2 * s)) := by
      linear_combination (-(r * C / 2)) * r3
    have hP' : r * C + r * (C / 2 + √3 / 2 * s) < 3 / 2 := by
      rw [e1]; linarith only [r3, mul_lt_mul_of_pos_left hP r0]
    have hq : r * (C / 2 + √3 / 2 * s) < 1 := by
      have e2 : r * C + r * (C / 2 + √3 / 2 * s) - 3 / 2 * (r * (C / 2 + √3 / 2 * s)) =
          √3 / 2 * (r * (√3 / 2 * C - 1 / 2 * s)) := by linear_combination (-(r * C / 4)) * r3
      have := mul_pos (half_pos r0) (mul_pos hr hS')
      linarith only [e1, hP', this]
    have S' := S.toShadow hq
    rcases lt_trichotomy k (2 * h * (1 - r * (C / 2 + √3 / 2 * s))) with hT | hN | hT
    · exact S'.hasInwardMotion (Or.inl hT)
    · rcases lt_trichotomy (2 * h ^ 2) 1 with hh | hh | hh
      · exact S'.obtuse hh hP'
      · exact absurd hc (by simp [hh, ← hN])
      · exact S'.near hh hN (depth_lt hP)
    · exact S'.split hT hP'

/-- The twisted solids that do not need `RightCase` and `WideCase`. -/
theorem twistedSeptopert_narrow {r h k ψ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hψ : 0 < |ψ|)
    (hψ' : |ψ| < Real.pi / 3) (hface : 2 * h * (r * Real.cos ψ) < h + k)
    (hc : k < 2 * h * (1 - r * Real.cos (Real.pi / 3 - |ψ|)) ∨ (r * Real.cos (Real.pi / 6 - |ψ|) < √3 / 2 ∧
      (h ^ 2 ≠ 1 / 2 ∨ k ≠ 2 * h * (1 - r * Real.cos (Real.pi / 3 - |ψ|))))) :
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k])) := by
  obtain ⟨d, δ, S⟩ := exists_twistedLevel hr h0 k0 hψ hψ' hface
  have hS' : 0 < Real.sin (Real.pi / 3 - |ψ|) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hS'
  rw [Real.cos_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six,
    Real.cos_pi_div_six, show ∀ a b : ℝ, 1 / 2 * a + b = a / 2 + b by intros; ring] at hc
  exact HasInwardMotion.isLocallyRupert (S.hasInwardMotion hr hS' (hc.imp_right fun h1 => ⟨h1.1, h1.2.imp_left
    fun h2 h3 => h2 (by linarith only [h3])⟩))

/-- **All twisted solids**, from the two remaining cases. -/
theorem twistedSeptopert_of (hR : RightCase) (hW : WideCase) {r h k ψ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k)
    (hψ : 0 < |ψ|) (hψ' : |ψ| < Real.pi / 3) (hface : 2 * h * (r * Real.cos ψ) < h + k) :
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k])) := by
  obtain ⟨d, δ, S⟩ := exists_twistedLevel hr h0 k0 hψ hψ' hface
  have hS : 0 < Real.sin |ψ| := Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_pos])
  have hS' : 0 < Real.sin (Real.pi / 3 - |ψ|) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hS'
  refine HasInwardMotion.isLocallyRupert ?_
  by_cases hT : k < 2 * h * (1 - r * (Real.cos |ψ| / 2 + √3 / 2 * Real.sin |ψ|))
  · exact S.hasInwardMotion hr hS' (Or.inl hT)
  by_cases hP : r * (√3 / 2 * Real.cos |ψ| + 1 / 2 * Real.sin |ψ|) < √3 / 2
  · by_cases hc : 2 * h ^ 2 = 1 ∧ k = 2 * h * (1 - r * (Real.cos |ψ| / 2 + √3 / 2 * Real.sin |ψ|))
    · exact hR _ d δ r h k _ _ hr hS hS' (Real.cos_sq_add_sin_sq _) hc.1 hc.2 (depth_lt hP) S
    · exact S.hasInwardMotion hr hS' (Or.inr ⟨hP, not_and_or.1 hc⟩)
  · have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have r0 : 0 < √3 := by positivity
    have e1 : 3 / 2 ≤ r * Real.cos |ψ| + r * (Real.cos |ψ| / 2 + √3 / 2 * Real.sin |ψ|) := by
      linear_combination √3 * not_lt.1 hP + (r * Real.cos |ψ| / 2 - 1 / 2) * r3
    have e2 : r * (Real.cos |ψ| / 2 + √3 / 2 * Real.sin |ψ|) < 2 * (r * Real.cos |ψ|) := by
      linear_combination mul_pos r0 (mul_pos hr hS') + (r * Real.cos |ψ| / 2) * r3
    exact hW _ d δ r h k _ _ hr hS hS' (Real.cos_sq_add_sin_sq _) (not_lt.1 hT) e1 (by linarith only [e1, e2])
      (by linarith only [S.corner hr hS']) S

end MinimalityExtra.TwistedSeptopert
