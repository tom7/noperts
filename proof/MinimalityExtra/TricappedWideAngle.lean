module

public import MinimalityExtra.PentagonLevelSide

/-!
# A wide angle in Noperts that are a tetrahedron with three caps

`quadrants` is the turn about a diagonal `ab` such that all vertices on the outline are in two opposite quadrants around the line `ab`. `order` shows that in a convex pentagon with
acute angles at one side the feet of all corners on this side are in order. `opposite` gives the heights from the faces: At an edge of a convex solid, the third corners
of the two faces are on different sides of each plane through the edge and another vertex.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace Minimality.WideAngle

open TricappedViews (inner3 eventually_pos gram det3_eq_zero on off off' Solid outer_perm)

/-! ### The turn about a diagonal -/

theorem expand (d u m y : ℝ³) (hd : ⟪d, u⟫ = 0) :
    ⟪d, d⟫ * ⟪u, u⟫ * ⟪m, y⟫ = ⟪u, u⟫ * ⟪m, d⟫ * ⟪d, y⟫ + ⟪d, d⟫ * ⟪m, u⟫ * ⟪u, y⟫ + ⟪cross d u, m⟫ * ⟪cross d u, y⟫ := by
  have e : ⟪cross d u, m⟫ * ⟪cross d u, y⟫ = ⟪m, y⟫ * (⟪d, d⟫ * ⟪u, u⟫ - ⟪d, u⟫ * ⟪d, u⟫) - ⟪m, d⟫ * (⟪d, y⟫ * ⟪u, u⟫ - ⟪d, u⟫ * ⟪u, y⟫) +
      ⟪m, u⟫ * (⟪d, y⟫ * ⟪d, u⟫ - ⟪d, d⟫ * ⟪u, y⟫) := by
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  rw [e, hd]; ring

theorem turn {d v m : ℝ³} (κ : ℝ) (y : ℝ³) (hd : ⟪d, v⟫ = 0) (hm : ⟪m, v⟫ = 0) :
    ⟪v, v⟫ * ⟪m, MinimalityExtra.cross (κ • d) y⟫ = κ * (⟪v, y⟫ * ⟪cross d v, m⟫) := by
  have e : ⟪v, v⟫ * ⟪m, MinimalityExtra.cross (κ • d) y⟫ - κ * (⟪v, y⟫ * ⟪cross d v, m⟫) =
      κ * (⟪m, v⟫ * ⟪d, cross y v⟫ - ⟪d, v⟫ * ⟪m, cross y v⟫) := by
    simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]
    simp [MinimalityExtra.cross]; ring
  rw [hd, hm] at e; linarith

theorem quadrants {V : Finset ℝ³} {a b u w : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (hu : u ≠ 0) (du : ⟪b - a, u⟫ = 0) (dw : ⟪b - a, w⟫ = 0)
    (wu : ⟪w, u⟫ = 0) (hoff : ∃ v ∈ V, ⟪w, v - a⟫ ≠ 0)
    (h : ∀ v ∈ V, v ≠ a → v ≠ b → (∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧ ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, v⟫) →
      0 < ⟪b - a, v - a⟫ ∧ ⟪b - a, v - b⟫ < 0 ∧ 0 < ⟪u, v - a⟫ * ⟪w, v - a⟫) : IsLocallyRupert V := by
  set d := b - a with hd
  set c := cross d u with hc
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have wd : ⟪w, d⟫ = 0 := by rw [real_inner_comm]; exact dw
  have W : ∀ y, ⟪d, d⟫ * ⟪u, u⟫ * ⟪w, y⟫ = ⟪c, w⟫ * ⟪c, y⟫ := fun y => by rw [expand d u w y du, wd, wu]; ring
  obtain ⟨v₀, hv₀, h₀⟩ := hoff
  by_cases d0 : d = 0
  · -- then `a = b`, and an extreme vertex in the direction `w` or `-w` is off the line
    exfalso
    have ab : b = a := sub_eq_zero.1 d0
    have w0 : w ≠ 0 := by rintro rfl; simp at h₀
    have no : ∀ v ∈ V, v ≠ a → ¬ ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 ∧ ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, v⟫ := fun v hv va hm => by
      have := (h v hv va (by rw [ab]; exact va) hm).1
      rw [d0, inner_zero_left] at this; exact lt_irrefl _ this
    have key : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ⟪m, v₀⟫ ≤ ⟪m, a⟫ := fun m m0 mu => by
      obtain ⟨v, hv, hm⟩ := V.exists_max_image (fun y => ⟪m, y⟫) ⟨a, ha⟩
      by_cases va : v = a
      · rw [← va]; exact hm _ hv₀
      · exact absurd ⟨m, m0, mu, hm⟩ (no v hv va)
    have k1 := key w w0 wu
    have k2 := key (-w) (neg_ne_zero.2 w0) (by rw [inner_neg_left, wu, neg_zero])
    rw [inner_neg_left, inner_neg_left] at k2
    exact h₀ (by rw [inner_sub_right]; linarith)
  have dd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 d0
  have cw : ⟪c, w⟫ ≠ 0 := fun h0 => by
    have := W (v₀ - a); rw [h0, zero_mul] at this
    exact h₀ ((mul_eq_zero.1 this).resolve_left (mul_pos dd uu).ne')
  refine hingeIsLocallyRupert V u a ((-⟪c, w⟫) • d) hu ⟨v₀, hv₀, fun h0 => ?_⟩ fun m m0 mu v hv hmax => ?_
  · have e : ⟪c, MinimalityExtra.cross ((-⟪c, w⟫) • d) (v₀ - a)⟫ = 0 := by rw [h0, inner_zero_right]
    have e1 : ⟪u, MinimalityExtra.cross ((-⟪c, w⟫) • d) (v₀ - a)⟫ = ⟪c, w⟫ * ⟪c, v₀ - a⟫ := by
      rw [hc]; simp only [inner3, cross_apply_zero, cross_apply_one, cross_apply_two]
      simp [MinimalityExtra.cross]; ring
    rw [h0, inner_zero_right, ← W] at e1
    exact h₀ ((mul_eq_zero.1 e1.symm).resolve_left (mul_pos dd uu).ne')
  by_cases va : v = a
  · left; rw [va, sub_self]; ext i; fin_cases i <;> simp [MinimalityExtra.cross]
  by_cases vb : v = b
  · left; rw [vb, ← hd]; ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  right
  obtain ⟨X0, X1, hP⟩ := h v hv va vb ⟨m, m0, mu, hmax⟩
  replace X1 : ⟪d, v - a⟫ < ⟪d, d⟫ := by
    have : ⟪d, v - b⟫ = ⟪d, v - a⟫ - ⟪d, d⟫ := by rw [← inner_sub_right]; congr 1; rw [hd]; abel
    linarith
  have ma : 0 ≤ ⟪m, v - a⟫ := by rw [inner_sub_right]; linarith [hmax a ha]
  have mb : ⟪m, d⟫ ≤ ⟪m, v - a⟫ := by rw [hd, inner_sub_right, inner_sub_right]; linarith [hmax b hb]
  have e := expand d u m (v - a) du
  rw [mu, mul_zero, zero_mul, add_zero, ← hc] at e
  have em := expand d u m m du
  rw [mu, mul_zero, zero_mul, add_zero, ← hc, real_inner_comm m d] at em
  have hW := W (v - a)
  have cv : ⟪c, v - a⟫ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hW
    rw [(mul_eq_zero.1 hW).resolve_left (mul_pos dd uu).ne', mul_zero] at hP
    exact lt_irrefl _ hP
  have hM : 0 < ⟪c, m⟫ * ⟪c, v - a⟫ := by
    rcases lt_trichotomy ⟪m, d⟫ 0 with h0 | h0 | h0
    · linarith [mul_pos (mul_pos uu (neg_pos.2 h0)) X0, mul_nonneg (mul_pos dd uu).le ma]
    · rw [h0] at e em
      simp only [mul_zero, zero_mul, zero_add] at e em
      have h1 : 0 ≤ ⟪c, m⟫ * ⟪c, v - a⟫ := e ▸ mul_nonneg (mul_pos dd uu).le ma
      refine lt_of_le_of_ne h1 (mul_ne_zero (fun h2 => ?_) cv).symm
      rw [h2, mul_zero] at em
      exact (mul_pos (mul_pos dd uu) (real_inner_self_pos.2 m0)).ne' em
    · linarith [mul_pos (mul_pos uu h0) (sub_pos.2 X1), mul_nonneg (mul_pos dd uu).le (sub_nonneg.2 mb)]
  have t := turn (-⟪c, w⟫) (v - a) du mu
  rw [← hc] at t
  have h1 : 0 < ⟪c, w⟫ * ⟪c, v - a⟫ * ⟪u, v - a⟫ := by rw [← hW]; linarith [mul_pos (mul_pos dd uu) hP]
  have h2 : 0 < (⟪c, w⟫ * ⟪u, v - a⟫ * ⟪c, m⟫) * (⟪c, v - a⟫ * ⟪c, v - a⟫) := by
    linarith [mul_pos h1 hM]
  have h3 := (pos_iff_pos_of_mul_pos h2).2 (mul_self_pos.2 cv)
  by_contra hn
  push Not at hn
  linarith [mul_nonneg uu.le hn]

/-- A point that is strictly inside the shadow is not extreme. -/
theorem not_extreme {V : Finset ℝ³} {u v m : ℝ³} {t : ℝ} (h : v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) (m0 : m ≠ 0) (mu : ⟪m, u⟫ = 0) :
    ¬ ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, v⟫ := by
  intro hm
  have hs : convexHull ℝ (V : Set ℝ³) ⊆ {y | ⟪m, y⟫ ≤ ⟪m, v⟫} :=
    convexHull_min (fun y hy => hm y hy) (convex_halfSpace_le (innerSL ℝ m).isLinear _)
  have hc : Tendsto (fun ε : ℝ => v + t • u + ε • m) (𝓝[>] 0) (𝓝 (v + t • u)) := by
    have : Continuous fun ε : ℝ => v + t • u + ε • m := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, ε0⟩ := ((hc.eventually (isOpen_interior.mem_nhds h)).and self_mem_nhdsWithin).exists
  have h2 : ⟪m, v + t • u + ε • m⟫ ≤ ⟪m, v⟫ := hs (interior_subset h1)
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, mu] at h2
  linarith [mul_pos (show 0 < ε from ε0) (real_inner_self_pos.2 m0)]

/-! ### The feet of the corners of a pentagon -/

theorem up {D x y α β : ℝ} (hx : 0 < x) (hD : x < D) (hy : 0 < y) (h0 : 0 < α * x + β * y) (h1 : α * D < α * x + β * y) : 0 < β := by
  by_contra hβ
  push Not at hβ
  have h2 := mul_nonneg (neg_nonneg.2 hβ) hy.le
  have h3 : 0 < α := by
    by_contra h; push Not at h
    linarith [mul_nonneg (neg_nonneg.2 h) hx.le]
  linarith [mul_pos h3 (sub_pos.2 hD)]

/-- The corners are `(0, 0)`, `(D, 0)`, `(x₂, y₂)`, `(x₃, y₃)`, `(x₄, y₄)`. -/
theorem order {D x₂ y₂ x₃ y₃ x₄ y₄ α β γ δ : ℝ} (p₃ : 0 < x₃) (q₃ : x₃ < D) (r₃ : 0 < y₃)
    (h1 : y₃ * x₄ < y₄ * x₃) (h2 : y₃ * (D - x₂) < y₂ * (D - x₃)) (hβ : 0 < β) (hδ : 0 < δ)
    (hA : α * (x₃ - x₂) + β * (y₃ - y₂) = 0) (hA' : α * (x₄ - x₃) + β * (y₄ - y₃) < 0)
    (hB : γ * (x₄ - x₃) + δ * (y₄ - y₃) = 0) (hB' : γ * (x₂ - x₃) + δ * (y₂ - y₃) < 0) : x₃ < x₂ := by
  by_contra hn
  push Not at hn
  have y32 : y₃ < y₂ := by
    by_contra h; push Not at h
    linarith only [h2, mul_nonneg (sub_nonneg.2 h) (sub_pos.2 q₃).le, mul_nonneg r₃.le (sub_nonneg.2 hn)]
  have q0 : 0 < x₃ - x₂ := by
    refine lt_of_le_of_ne (sub_nonneg.2 hn) fun h => ?_
    rw [← h] at hA
    linarith only [hA, mul_pos hβ (sub_pos.2 y32)]
  have k1 : (y₂ - y₃) * (x₄ - x₃) + (x₃ - x₂) * (y₄ - y₃) < 0 := by
    have : β * ((y₂ - y₃) * (x₄ - x₃) + (x₃ - x₂) * (y₄ - y₃)) < 0 := by
      have e : β * ((y₂ - y₃) * (x₄ - x₃) + (x₃ - x₂) * (y₄ - y₃)) = (x₃ - x₂) * (α * (x₄ - x₃) + β * (y₄ - y₃)) := by
        linear_combination (-(x₄ - x₃)) * hA
      rw [e]; exact mul_neg_of_pos_of_neg q0 hA'
    by_contra h; push Not at h
    linarith [mul_nonneg hβ.le h]
  have x43 : x₄ < x₃ := by
    by_contra h; push Not at h
    have : y₃ < y₄ := by
      by_contra h'; push Not at h'
      linarith only [h1, mul_nonneg r₃.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h') p₃.le]
    linarith [mul_nonneg (sub_pos.2 y32).le (sub_nonneg.2 h), mul_pos q0 (sub_pos.2 this)]
  have e : δ * ((y₂ - y₃) * (x₄ - x₃) + (x₃ - x₂) * (y₄ - y₃)) = (x₄ - x₃) * (γ * (x₂ - x₃) + δ * (y₂ - y₃)) := by
    linear_combination (x₃ - x₂) * hB
  linarith [mul_pos_of_neg_of_neg (sub_neg.2 x43) hB', mul_neg_of_pos_of_neg hδ k1]

/-- All feet of the corners of the pentagon are in order. -/
theorem feet {x : Fin 7 → ℝ³} {u : ℝ³} {r : Fin 5 → Fin 7} (hr : Function.Injective r) (h : HasOutline x u r) (hl : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (h2 : ⟪x (r 1) - x (r 0), x (r 2) - x (r 1)⟫ < 0) (h4 : 0 < ⟪x (r 1) - x (r 0), x (r 4) - x (r 0)⟫) :
    ∀ i, i ≠ 0 → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0 := by
  obtain ⟨hu, h⟩ := h
  set d := x (r 1) - x (r 0) with hd
  have du : ⟪d, u⟫ = 0 := by rw [real_inner_comm]; exact hl
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have dd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 fun h0 => by rw [h0, inner_zero_left] at h4; exact lt_irrefl _ h4
  set P : Fin 5 → ℝ³ := fun i => x (r i) - x (r 0) with hP
  have sub : ∀ (m : ℝ³) (i j : Fin 5), ⟪m, x (r i) - x (r j)⟫ = ⟪m, P i⟫ - ⟪m, P j⟫ := fun m i j => by
    simp only [hP, inner_sub_right]; ring
  have P0 : ∀ m : ℝ³, ⟪m, P 0⟫ = 0 := fun m => by simp [hP]
  have side : ∀ i : Fin 5, ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, P (i + 1)⟫ = ⟪m, P i⟫ ∧ ∀ j, j ≠ i → j ≠ i + 1 → ⟪m, P j⟫ < ⟪m, P i⟫ := fun i => by
    obtain ⟨m, a1, a2, a3⟩ := h i
    rw [sub] at a2
    refine ⟨m, a1, by linarith, fun j j1 j2 => ?_⟩
    have := a3 (r j) (hr.ne j1) (hr.ne j2)
    rw [sub] at this; linarith
  set c := cross d u with hc
  have cd : ⟪c, P 1⟫ = 0 := by change ⟪cross d u, d⟫ = 0; rw [inner_cross_left]
  -- the scale `K` puts the pentagon above its level side
  obtain ⟨m₀, m0u, m01, m0⟩ := side 0
  change ⟪m₀, d⟫ = _ at m01
  rw [P0] at m01 m0
  set K := -⟪c, m₀⟫ with hK
  have ex : ∀ m y : ℝ³, ⟪m, u⟫ = 0 → ⟪d, d⟫ * ⟪u, u⟫ * ⟪m, y⟫ = ⟪u, u⟫ * ⟪m, d⟫ * ⟪d, y⟫ + ⟪c, m⟫ * ⟪c, y⟫ := fun m y hm => by
    rw [expand d u m y du, hm]; ring
  have Yp : ∀ j, j ≠ 0 → j ≠ 1 → 0 < K * ⟪c, P j⟫ := fun j j0 j1 => by
    have := ex m₀ (P j) m0u
    rw [m01] at this
    linarith [mul_neg_of_pos_of_neg (mul_pos dd uu) (m0 j j0 j1)]
  have K0 : K ≠ 0 := fun h0 => by have := Yp 2 (by decide) (by decide); rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have KK := mul_self_pos.2 K0
  -- normals of the sides in the coordinates `X = ⟪d, _⟫`, `Y = K * ⟪c, _⟫`
  have side' : ∀ i : Fin 5, ∃ α β : ℝ, α * ⟪d, P (i + 1)⟫ + β * (K * ⟪c, P (i + 1)⟫) = α * ⟪d, P i⟫ + β * (K * ⟪c, P i⟫) ∧
      ∀ j, j ≠ i → j ≠ i + 1 → α * ⟪d, P j⟫ + β * (K * ⟪c, P j⟫) < α * ⟪d, P i⟫ + β * (K * ⟪c, P i⟫) := fun i => by
    obtain ⟨m, a1, a2, a3⟩ := side i
    have e : ∀ j, K * K * (⟪d, d⟫ * ⟪u, u⟫) * ⟪m, P j⟫ = K * K * (⟪u, u⟫ * ⟪m, d⟫) * ⟪d, P j⟫ + K * ⟪c, m⟫ * (K * ⟪c, P j⟫) := fun j => by
      linear_combination (K * K) * ex m (P j) a1
    refine ⟨K * K * (⟪u, u⟫ * ⟪m, d⟫), K * ⟪c, m⟫, by rw [← e, ← e, a2], fun j j1 j2 => ?_⟩
    rw [← e, ← e]; exact mul_lt_mul_of_pos_left (a3 j j1 j2) (mul_pos KK (mul_pos dd uu))
  have X0 : ⟪d, P 0⟫ = 0 := P0 d
  have Y0 : K * ⟪c, P 0⟫ = 0 := by rw [P0, mul_zero]
  have X1 : ⟪d, P 1⟫ = ⟪d, d⟫ := rfl
  have Y1 : K * ⟪c, P 1⟫ = 0 := by rw [cd, mul_zero]
  have y2 := Yp 2 (by decide) (by decide)
  have y3 := Yp 3 (by decide) (by decide)
  have y4 := Yp 4 (by decide) (by decide)
  have x2 : ⟪d, P 2⟫ < ⟪d, d⟫ := by rw [sub, X1] at h2; linarith
  have x4 : 0 < ⟪d, P 4⟫ := h4
  obtain ⟨a, b, s1, s1'⟩ := side' 1
  obtain ⟨α, β, s2, s2'⟩ := side' 2
  obtain ⟨γ, δ, s3, s3'⟩ := side' 3
  obtain ⟨g, k, s4, s4'⟩ := side' 4
  have s10 := s1' 0 (by decide) (by decide)
  have s13 := s1' 3 (by decide) (by decide)
  have s14 := s1' 4 (by decide) (by decide)
  have s20 := s2' 0 (by decide) (by decide)
  have s21 := s2' 1 (by decide) (by decide)
  have s24 := s2' 4 (by decide) (by decide)
  have s30 := s3' 0 (by decide) (by decide)
  have s31 := s3' 1 (by decide) (by decide)
  have s32 := s3' 2 (by decide) (by decide)
  have s41 := s4' 1 (by decide) (by decide)
  have s42 := s4' 2 (by decide) (by decide)
  have s43 := s4' 3 (by decide) (by decide)
  change a * ⟪d, P 2⟫ + b * (K * ⟪c, P 2⟫) = _ at s1
  change α * ⟪d, P 3⟫ + β * (K * ⟪c, P 3⟫) = _ at s2
  change γ * ⟪d, P 4⟫ + δ * (K * ⟪c, P 4⟫) = _ at s3
  change g * ⟪d, P 0⟫ + k * (K * ⟪c, P 0⟫) = _ at s4
  simp only [X0, Y0, X1, Y1, mul_zero, add_zero] at s1 s10 s13 s14 s20 s21 s30 s31 s4 s41 s42 s43
  generalize e2 : ⟪d, P 2⟫ = p2 at *
  generalize e4 : ⟪d, P 4⟫ = p4 at *
  generalize e3 : ⟪d, P 3⟫ = p3 at *
  generalize K * ⟪c, P 2⟫ = q2 at *
  generalize K * ⟪c, P 3⟫ = q3 at *
  generalize K * ⟪c, P 4⟫ = q4 at *
  generalize ⟪d, d⟫ = D at *
  have a0 : 0 < a := (pos_iff_pos_of_mul_pos s10).2 dd
  have b0 : 0 < b := by
    refine (pos_iff_pos_of_mul_pos (b := q2) ?_).2 y2
    linarith [mul_pos a0 (sub_pos.2 x2)]
  have g0 : g < 0 := by by_contra hn; push Not at hn; linarith [mul_nonneg hn dd.le]
  have k0 : 0 < k := by
    refine (pos_iff_pos_of_mul_pos (b := q4) ?_).2 y4
    linarith [mul_pos (neg_pos.2 g0) x4]
  -- the feet are between `0` and `D`
  have lo : ∀ X Y, 0 < Y → g * X + k * Y < g * p4 + k * q4 → 0 < X ∧ Y * p4 < q4 * X := fun X Y hY hh => by
    have hh' : k * Y < -g * X := by linarith
    refine ⟨(pos_iff_pos_of_mul_pos (lt_trans (mul_pos k0 hY) hh')).1 (neg_pos.2 g0), ?_⟩
    have : 0 < k * (q4 * X - Y * p4) := by
      have e : k * (q4 * X - Y * p4) = p4 * (-g * X - k * Y) := by linear_combination (-X) * s4
      rw [e]; exact mul_pos x4 (by linarith)
    linarith [(pos_iff_pos_of_mul_pos this).1 k0]
  have hi : ∀ X Y, 0 < Y → a * X + b * Y < a * D → X < D ∧ Y * (D - p2) < q2 * (D - X) := fun X Y hY hh => by
    have hh' : b * Y < a * (D - X) := by linarith
    refine ⟨by linarith [(pos_iff_pos_of_mul_pos (lt_trans (mul_pos b0 hY) hh')).1 a0], ?_⟩
    have : 0 < b * (q2 * (D - X) - Y * (D - p2)) := by
      have e : b * (q2 * (D - X) - Y * (D - p2)) = (D - p2) * (a * (D - X) - b * Y) := by linear_combination (D - X) * s1
      rw [e]; exact mul_pos (sub_pos.2 x2) (by linarith)
    linarith [(pos_iff_pos_of_mul_pos this).1 b0]
  obtain ⟨l3, l3'⟩ := lo p3 q3 y3 (by linarith)
  obtain ⟨l2, -⟩ := lo p2 q2 y2 (by linarith)
  obtain ⟨u3, u3'⟩ := hi p3 q3 y3 (by linarith)
  obtain ⟨u4, -⟩ := hi p4 q4 y4 (by linarith)
  have hβ : 0 < β := up l2 x2 y2 s20 s21
  have hδ : 0 < δ := up l3 u3 y3 s30 s31
  have r1 : p3 < p2 := order (α := α) (γ := γ) l3 u3 y3 l3' u3' hβ hδ (by linarith) (by linarith) (by linarith only [s3]) (by linarith)
  have r2 : D - p3 < D - p4 := order (D := D) (x₂ := D - p4) (y₂ := q4) (x₃ := D - p3) (y₃ := q3) (x₄ := D - p2) (y₄ := q2) (α := -γ) (β := δ) (γ := -α) (δ := β)
    (by linarith) (by linarith) y3 u3' (by linarith) hδ hβ (by linarith only [s3]) (by linarith) (by linarith only [s2]) (by linarith)
  intro i i0
  rw [sub]
  fin_cases i
  · exact absurd rfl i0
  · change ⟪d, P 2⟫ - ⟪d, P 1⟫ < 0; rw [sub] at h2; exact h2
  · change ⟪d, P 3⟫ - ⟪d, P 2⟫ < 0; rw [e2, e3]; linarith
  · change ⟪d, P 4⟫ - ⟪d, P 3⟫ < 0; rw [e3, e4]; linarith
  · change ⟪d, P 0⟫ - ⟪d, P 4⟫ < 0; rw [e4, P0]; linarith

/-! ### Heights at an edge -/

/-- Two faces with the normals `E` and `F` at the edge `e`, with the third corners `p` and `q`. The plane perpendicular to `u` contains `e` and another vertex `c`. -/
theorem opposite {u E F e c p q : ℝ³} (hu : u ≠ 0) (he : e ≠ 0) (Ee : ⟪E, e⟫ = 0) (Fe : ⟪F, e⟫ = 0) (ue : ⟪u, e⟫ = 0) (uc : ⟪u, c⟫ = 0)
    (Ep : ⟪E, p⟫ = 0) (Fq : ⟪F, q⟫ = 0) (Ec : ⟪E, c⟫ < 0) (Eq : ⟪E, q⟫ < 0) (Fc : ⟪F, c⟫ < 0) (Fp : ⟪F, p⟫ < 0) : ⟪u, p⟫ * ⟪u, q⟫ < 0 := by
  have D := det3_eq_zero he Ee Fe ue
  have g1 := gram E F u c p q
  have g2 := gram E F u c p u
  rw [D, zero_mul, uc, Ep, Fq] at g1
  rw [D, zero_mul, uc, Ep] at g2
  have p0 : ⟪u, p⟫ ≠ 0 := fun h0 => by
    rw [h0] at g2
    linarith [mul_pos (mul_pos_of_neg_of_neg Ec Fp) (real_inner_self_pos.2 hu)]
  have h1 := mul_pos_of_neg_of_neg Ec Fp
  have h2 := mul_pos_of_neg_of_neg Eq Fc
  by_contra hn; push Not at hn
  linarith [mul_nonneg h1.le hn, mul_pos h2 (mul_self_pos.2 p0),
    show ⟪E, c⟫ * ⟪F, p⟫ * (⟪u, p⟫ * ⟪u, q⟫) + ⟪E, q⟫ * ⟪F, c⟫ * (⟪u, p⟫ * ⟪u, p⟫) = 0 by linear_combination (-⟪u, p⟫) * g1]

section
variable {x : Fin 7 → ℝ³} {u : ℝ³}

theorem heights (h : Solid x) (hu : u ≠ 0) (h1 : ⟪u, x 1 - x 0⟫ = 0) (h2 : ⟪u, x 2 - x 0⟫ = 0) :
    ⟪u, x 4 - x 0⟫ * ⟪u, x 6 - x 0⟫ < 0 ∧ ⟪u, x 4 - x 0⟫ * ⟪u, x 5 - x 0⟫ < 0 ∧ ⟪u, x 4 - x 0⟫ * ⟪u, x 3 - x 0⟫ < 0 := by
  obtain ⟨n014, h014⟩ := h {0, 1, 4} (by decide)
  obtain ⟨n016, h016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n024, h024⟩ := h {0, 2, 4} (by decide)
  obtain ⟨n025, h025⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n124, h124⟩ := h {1, 2, 4} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  have ne : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 := fun i j hij => sub_ne_zero.2 (h.injective.ne hij)
  have s : ∀ i : Fin 7, ⟪u, x i - x 1⟫ = ⟪u, x i - x 0⟫ := fun i => by simp only [inner_sub_right] at h1 ⊢; linarith
  refine ⟨opposite (e := x 1 - x 0) (c := x 2 - x 0) hu (ne 1 0 (by decide)) (on h014 1 0) (on h016 1 0) h1 h2 (on h014 4 0) (on h016 6 0) (off h014 2 0) (off h014 6 0)
      (off h016 2 0) (off h016 4 0),
    opposite (e := x 2 - x 0) (c := x 1 - x 0) hu (ne 2 0 (by decide)) (on h024 2 0) (on h025 2 0) h2 h1 (on h024 4 0) (on h025 5 0) (off h024 1 0) (off h024 5 0)
      (off h025 1 0) (off h025 4 0), ?_⟩
  have := opposite (u := u) (e := x 2 - x 1) (c := x 0 - x 1) hu (ne 2 1 (by decide)) (on h124 2 1) (on h123 2 1) (by rw [s]; exact h2) (by rw [s]; simp) (on h124 4 1)
    (on h123 3 1) (off h124 0 1) (off h124 3 1) (off h123 0 1) (off h123 4 1)
  rwa [s, s] at this

theorem acute {a b c : ℝ³} (h : EuclideanGeometry.angle a b c < Real.pi / 2) : 0 < ⟪a - b, c - b⟫ := by
  by_contra hn; push Not at hn
  refine absurd h (not_lt.2 ?_)
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.pi_div_two_le_arccos]
  exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)

theorem pentagonAcute : PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert := fun x u r hr h hl hh h2 h4 =>
  pentagonWithLevelSideIsLocallyRupert x u r h hl hh (feet hr h hl h2 h4)

theorem wide (h : Solid x) (hL : ¬ IsLocallyRupert (univ.image x)) (h1 : ⟪u, x 1 - x 0⟫ = 0) (h2 : ⟪u, x 2 - x 0⟫ = 0)
    (ho : HasOutline x u ![1, 2, 5, 0, 6]) :
    Real.pi / 2 ≤ EuclideanGeometry.angle (x 2) (x 1) (x 6) ∨ Real.pi / 2 ≤ EuclideanGeometry.angle (x 1) (x 2) (x 5) := by
  by_contra hc
  push Not at hc
  have a1 := acute hc.1
  have a2 := acute hc.2
  obtain ⟨h6, h5, -⟩ := heights h ho.1 h1 h2
  have s : ∀ i : Fin 7, ⟪u, x i - x 1⟫ = ⟪u, x i - x 0⟫ := fun i => by simp only [inner_sub_right] at h1 ⊢; linarith
  refine hL (pentagonAcute x u _ (by decide) ho ((s 2).trans h2) ?_ ?_ a1)
  · rcases lt_or_ge 0 ⟪u, x 4 - x 0⟫ with h4 | h4
    · right
      have k5 : ⟪u, x 5 - x 0⟫ < 0 := by by_contra hn; push Not at hn; linarith [mul_nonneg h4.le hn]
      have k6 : ⟪u, x 6 - x 0⟫ < 0 := by by_contra hn; push Not at hn; linarith [mul_nonneg h4.le hn]
      intro i
      change ⟪u, _ - x 1⟫ ≤ 0
      rw [s]
      fin_cases i
      exacts [h1.le, h2.le, k5.le, by simp, k6.le]
    · left
      have k5 : 0 < ⟪u, x 5 - x 0⟫ := by by_contra hn; push Not at hn; linarith [mul_nonneg_of_nonpos_of_nonpos h4 hn]
      have k6 : 0 < ⟪u, x 6 - x 0⟫ := by by_contra hn; push Not at hn; linarith [mul_nonneg_of_nonpos_of_nonpos h4 hn]
      intro i
      change 0 ≤ ⟪u, _ - x 1⟫
      rw [s]
      fin_cases i
      exacts [h1.ge, h2.ge, k5.le, by simp, k6.le]
  · change ⟪x 2 - x 1, x 5 - x 2⟫ < 0
    rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith

/-- A vertex with three neighbors is not extreme if its three faces are visible. -/
theorem cap_hidden {E F G v m p q r : ℝ³} (Ep : ⟪E, p⟫ = 0) (Eq : ⟪E, q⟫ = 0) (Er : ⟪E, r⟫ < 0) (Fp : ⟪F, p⟫ = 0) (Fq : ⟪F, q⟫ < 0) (Fr : ⟪F, r⟫ = 0)
    (Gp : ⟪G, p⟫ < 0) (Gq : ⟪G, q⟫ = 0) (Gr : ⟪G, r⟫ = 0) (hE : 0 < ⟪E, v⟫) (hF : 0 < ⟪F, v⟫) (hG : 0 < ⟪G, v⟫) (m0 : m ≠ 0) (mv : ⟪m, v⟫ = 0)
    (mp : ⟪m, p⟫ ≤ 0) (mq : ⟪m, q⟫ ≤ 0) (mr : ⟪m, r⟫ ≤ 0) : False := by
  have hD : det3 E F G ≠ 0 := fun h0 => by
    have := gram E F G p q r
    rw [h0, Ep, Eq, Fp, Fr, Gq, Gr] at this
    linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg Er Fq) Gp]
  -- `v` is a combination of `p`, `q`, `r`
  have e : ∀ n : ℝ³, ⟪E, r⟫ * ⟪F, q⟫ * ⟪G, p⟫ * ⟪n, v⟫ = ⟪F, q⟫ * ⟪G, p⟫ * ⟪E, v⟫ * ⟪n, r⟫ + ⟪E, r⟫ * ⟪G, p⟫ * ⟪F, v⟫ * ⟪n, q⟫ + ⟪E, r⟫ * ⟪F, q⟫ * ⟪G, v⟫ * ⟪n, p⟫ := by
    intro n
    set z := (⟪E, r⟫ * ⟪F, q⟫ * ⟪G, p⟫) • v - (⟪F, q⟫ * ⟪G, p⟫ * ⟪E, v⟫) • r - (⟪E, r⟫ * ⟪G, p⟫ * ⟪F, v⟫) • q - (⟪E, r⟫ * ⟪F, q⟫ * ⟪G, v⟫) • p with hz
    have iz : ∀ n : ℝ³, ⟪n, z⟫ = ⟪E, r⟫ * ⟪F, q⟫ * ⟪G, p⟫ * ⟪n, v⟫ - ⟪F, q⟫ * ⟪G, p⟫ * ⟪E, v⟫ * ⟪n, r⟫ - ⟪E, r⟫ * ⟪G, p⟫ * ⟪F, v⟫ * ⟪n, q⟫ -
        ⟪E, r⟫ * ⟪F, q⟫ * ⟪G, v⟫ * ⟪n, p⟫ := fun n => by simp only [hz, inner_sub_right, inner_smul_right]
    have z0 : z = 0 := by
      by_contra hz0
      exact hD (det3_eq_zero hz0 (by rw [iz, Ep, Eq]; ring) (by rw [iz, Fp, Fr]; ring) (by rw [iz, Gq, Gr]; ring))
    have := iz n
    rw [z0, inner_zero_right] at this; linarith
  have em := e m
  have c1 := mul_pos (mul_pos_of_neg_of_neg Fq Gp) hE
  have c2 := mul_pos (mul_pos_of_neg_of_neg Er Gp) hF
  have c3 := mul_pos (mul_pos_of_neg_of_neg Er Fq) hG
  rw [mv, mul_zero] at em
  have t1 := mul_nonneg c1.le (neg_nonneg.2 mr)
  have t2 := mul_nonneg c2.le (neg_nonneg.2 mq)
  have t3 := mul_nonneg c3.le (neg_nonneg.2 mp)
  have zr : ⟪m, r⟫ = 0 := (mul_eq_zero.1 (by linarith : _ * ⟪m, r⟫ = 0)).resolve_left c1.ne'
  have zq : ⟪m, q⟫ = 0 := (mul_eq_zero.1 (by linarith : _ * ⟪m, q⟫ = 0)).resolve_left c2.ne'
  have zp : ⟪m, p⟫ = 0 := (mul_eq_zero.1 (by linarith : _ * ⟪m, p⟫ = 0)).resolve_left c3.ne'
  have g := gram E F G p q r
  have dp : det3 p q r = 0 := det3_eq_zero m0 (by rw [real_inner_comm]; exact zp) (by rw [real_inner_comm]; exact zq) (by rw [real_inner_comm]; exact zr)
  rw [dp, Ep, Eq, Fp, Fr, Gq, Gr] at g
  linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg Er Fq) Gp]

theorem wideHidden (h : Solid x) (hL : ¬ IsLocallyRupert (univ.image x)) {m l n n' : ℝ³} (h1 : ⟪u, x 1 - x 0⟫ = 0) (h2 : ⟪u, x 2 - x 0⟫ = 0)
    (h4 : 0 < ⟪u, x 4 - x 0⟫) (hm : IsOuterNormal x {1, 2, 3} m) (hl : IsOuterNormal x {1, 2, 4} l) (hn : IsOuterNormal x {0, 1, 4} n)
    (hn' : IsOuterNormal x {0, 2, 4} n') (mu : ⟪m, u⟫ < 0) (hc : ⟪l, u⟫ < 0 ∨ 0 < ⟪n, u⟫ ∧ 0 < ⟪n', u⟫) :
    ∃ j, j ≠ 1 ∧ j ≠ 2 ∧ (Real.pi / 2 ≤ EuclideanGeometry.angle (x 2) (x 1) (x j) ∨ Real.pi / 2 ≤ EuclideanGeometry.angle (x 1) (x 2) (x j)) := by
  by_contra hw
  push Not at hw
  have hu : u ≠ 0 := by rintro rfl; simp at h4
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  obtain ⟨k6, k5, k3⟩ := heights h hu h1 h2
  have s : ∀ i : Fin 7, ⟪u, x i - x 1⟫ = ⟪u, x i - x 0⟫ := fun i => by simp only [inner_sub_right] at h1 ⊢; linarith
  have low : ∀ i : Fin 7, ⟪u, x 4 - x 0⟫ * ⟪u, x i - x 0⟫ < 0 → ⟪u, x i - x 1⟫ < 0 := fun i hi => by
    rw [s]; by_contra hn; push Not at hn; linarith [mul_nonneg h4.le hn]
  replace k6 := low 6 k6
  replace k5 := low 5 k5
  replace k3 := low 3 k3
  have k0 : ⟪u, x 0 - x 1⟫ = 0 := by rw [s]; simp
  have k4 : 0 < ⟪u, x 4 - x 1⟫ := by rw [s]; exact h4
  set d := x 2 - x 1 with hd
  have du : ⟪d, u⟫ = 0 := by rw [real_inner_comm, hd, s]; exact h2
  have d0 : d ≠ 0 := sub_ne_zero.2 (h.injective.ne (by decide))
  have dd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 d0
  set c := cross d u with hc'
  set w := ⟪c, m⟫ • c with hw'
  have iw : ∀ y, ⟪w, y⟫ = ⟪c, m⟫ * ⟪c, y⟫ := fun y => real_inner_smul_left _ _ _
  clear_value w
  have cd : ⟪c, d⟫ = 0 := inner_cross_left _ _
  have cu : ⟪c, u⟫ = 0 := inner_cross_right _ _
  have ex : ∀ q y : ℝ³, ⟪q, d⟫ = 0 → ⟪d, d⟫ * ⟪u, u⟫ * ⟪q, y⟫ = ⟪d, d⟫ * ⟪q, u⟫ * ⟪u, y⟫ + ⟪c, q⟫ * ⟪c, y⟫ := fun q y hq => by
    rw [expand d u q y du, hq]; ring
  -- all vertices but the cap are on one side of `ab`
  have Y : ∀ i : Fin 7, ⟪m, x i - x 1⟫ ≤ 0 → ⟪u, x i - x 1⟫ ≤ 0 → ⟪m, x i - x 1⟫ < 0 ∨ ⟪u, x i - x 1⟫ < 0 → ⟪w, x i - x 1⟫ < 0 := fun i a1 a2 a3 => by
    have e := ex m (x i - x 1) (on hm 2 1)
    rw [iw]
    have t1 := mul_nonneg (mul_pos dd uu).le (neg_nonneg.2 a1)
    have t2 := mul_nonneg (mul_pos dd (neg_pos.2 mu)).le (neg_nonneg.2 a2)
    rcases a3 with a3 | a3
    · linarith [mul_pos (mul_pos dd uu) (neg_pos.2 a3)]
    · linarith [mul_pos (mul_pos dd (neg_pos.2 mu)) (neg_pos.2 a3)]
  have w0 := Y 0 (off hm 0 1).le k0.le (Or.inl (off hm 0 1))
  have w3 := Y 3 (on hm 3 1).le k3.le (Or.inr k3)
  have w5 := Y 5 (off hm 5 1).le k5.le (Or.inr k5)
  have w6 := Y 6 (off hm 6 1).le k6.le (Or.inr k6)
  -- the cap: on the other side, or its face at `ab` becomes visible
  have lw : 0 < ⟪l, w⟫ := by
    have e := ex l (x 0 - x 1) (on hl 2 1)
    rw [k0, mul_zero, zero_add] at e
    have e1 : ⟪l, w⟫ = ⟪c, m⟫ * ⟪c, l⟫ := by rw [real_inner_comm, iw]
    have e2 : 0 < ⟪l, w⟫ * -⟪w, x 0 - x 1⟫ * 1 := by
      rw [e1, iw]
      have cm : ⟪c, m⟫ ≠ 0 := fun h0 => by rw [iw, h0, zero_mul] at w0; exact lt_irrefl _ w0
      have := mul_pos (mul_self_pos.2 cm) (mul_pos (mul_pos dd uu) (neg_pos.2 (off hl 0 1)))
      nlinarith only [e, this]
    rw [mul_one] at e2
    exact (pos_iff_pos_of_mul_pos e2).2 (neg_pos.2 w0)
  have cap : 0 < ⟪w, x 4 - x 1⟫ ∨ 0 ≤ ⟪l, u⟫ ∧ 0 < ⟪n, u⟫ ∧ 0 < ⟪n', u⟫ := by
    rcases lt_or_ge ⟪l, u⟫ 0 with h0 | h0
    · left
      have e := ex l (x 4 - x 1) (on hl 2 1)
      rw [on hl 4 1, mul_zero] at e
      have e1 : ⟪l, w⟫ = ⟪c, m⟫ * ⟪c, l⟫ := by rw [real_inner_comm, iw]
      have p1 : 0 < ⟪c, l⟫ * ⟪c, x 4 - x 1⟫ := by linarith [mul_pos (mul_pos dd (neg_pos.2 h0)) k4]
      have p2 : 0 < ⟪c, l⟫ * ⟪c, l⟫ * ⟪w, x 4 - x 1⟫ := by
        rw [iw]; rw [e1] at lw; linarith [mul_pos lw p1]
      exact (pos_iff_pos_of_mul_pos p2).1 (mul_self_pos.2 (by rintro h0; rw [h0] at p1; simp at p1))
    · exact Or.inr ⟨h0, hc.resolve_left (not_lt.2 h0)⟩
  -- the tilt
  have E : ∀ i : Fin 7, ⟪w, x i - x 1⟫ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(⟪u, u⟫ * ⟪w, x i - x 1⟫) + ε * (⟪w, w⟫ * ⟪u, x i - x 1⟫) := fun i hi =>
    eventually_pos _ (by linarith [mul_pos uu (neg_pos.2 hi)])
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪u, u⟫ * ⟪w, x 4 - x 1⟫ + ε * -(⟪w, w⟫ * ⟪u, x 4 - x 1⟫) ∨
      0 < ⟪l, u⟫ + ε * ⟪l, w⟫ ∧ 0 < ⟪n, u⟫ + ε * ⟪n, w⟫ ∧ 0 < ⟪n', u⟫ + ε * ⟪n', w⟫ := by
    rcases cap with h0 | ⟨h0, h5, h6⟩
    · exact (eventually_pos _ (mul_pos uu h0)).mono fun _ => Or.inl
    · filter_upwards [eventually_pos ⟪n, w⟫ h5, eventually_pos ⟪n', w⟫ h6, self_mem_nhdsWithin] with ε a1 a2 a3
      exact Or.inr ⟨add_pos_of_nonneg_of_pos h0 (mul_pos a3 lw), a1, a2⟩
  obtain ⟨ε, ⟨⟨⟨⟨e0, e3⟩, e5⟩, e6⟩, e4⟩, ε0⟩ := ((((((E 0 w0).and (E 3 w3)).and (E 5 w5)).and (E 6 w6)).and E4).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have wu : ⟪w, u⟫ = 0 := by rw [iw, cu, mul_zero]
  have wd : ⟪w, d⟫ = 0 := by rw [iw, cd, mul_zero]
  set v := u + ε • w with hv
  set z := ⟪u, u⟫ • w - (ε * ⟪w, w⟫) • u with hz
  have iv : ∀ y : ℝ³, ⟪v, y⟫ = ⟪u, y⟫ + ε * ⟪w, y⟫ := fun y => by rw [hv, inner_add_left, real_inner_smul_left]
  have iv' : ∀ y : ℝ³, ⟪y, v⟫ = ⟪y, u⟫ + ε * ⟪y, w⟫ := fun y => by rw [hv, inner_add_right, inner_smul_right]
  have iz : ∀ y : ℝ³, ⟪z, y⟫ = ⟪u, u⟫ * ⟪w, y⟫ - ε * ⟪w, w⟫ * ⟪u, y⟫ := fun y => by
    rw [hz, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have v0 : v ≠ 0 := fun h0 => by
    have := iv u; rw [h0, inner_zero_left, wu] at this; linarith
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ i)
  have good : ∀ i : Fin 7, ⟪u, x i - x 1⟫ ≤ 0 → ⟪w, x i - x 1⟫ < 0 → 0 < -(⟪u, u⟫ * ⟪w, x i - x 1⟫) + ε * (⟪w, w⟫ * ⟪u, x i - x 1⟫) →
      0 < ⟪v, x i - x 1⟫ * ⟪z, x i - x 1⟫ := fun i a1 a2 a3 => by
    refine mul_pos_of_neg_of_neg ?_ ?_
    · rw [iv]; linarith [mul_pos ε0 (neg_pos.2 a2)]
    · rw [iz]; linarith
  refine hL (quadrants (a := x 1) (b := x 2) (u := v) (w := z) (mem 1) (mem 2) v0 ?_ ?_ ?_ ⟨x 0, mem 0, ?_⟩ ?_)
  · rw [← hd, iv', du, real_inner_comm, wd]; ring
  · rw [← hd, real_inner_comm, iz, wd, show ⟪u, d⟫ = 0 by rw [real_inner_comm]; exact du]; ring
  · rw [iz, iv', iv', wu, real_inner_comm w u, wu]; ring
  · intro h0; have := good 0 k0.le w0 e0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  · intro y hy ya yb hmax
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have i1 : i ≠ 1 := fun e => ya (by rw [e])
    have i2 : i ≠ 2 := fun e => yb (by rw [e])
    obtain ⟨b1, b2⟩ := hw i i1 i2
    refine ⟨acute b1, ?_, ?_⟩
    · have := acute b2
      rw [← neg_sub (x 2) (x 1), inner_neg_left] at this; linarith
    fin_cases i
    · exact good 0 k0.le w0 e0
    · exact absurd rfl i1
    · exact absurd rfl i2
    · exact good 3 k3.le w3 e3
    · change 0 < ⟪v, x 4 - x 1⟫ * ⟪z, x 4 - x 1⟫
      rcases e4 with e4 | ⟨a1, a2, a3⟩
      · have zp : 0 < ⟪z, x 4 - x 1⟫ := by rw [iz]; linarith
        have wp : 0 < ⟪w, x 4 - x 1⟫ := by
          refine (pos_iff_pos_of_mul_pos (a := ⟪u, u⟫) ?_).1 uu
          linarith [mul_nonneg ε0.le (mul_nonneg (real_inner_self_nonneg (x := w)) k4.le)]
        refine mul_pos ?_ zp
        rw [iv]; linarith [mul_pos ε0 wp]
      · exfalso
        obtain ⟨q, q0, qv, hq⟩ := hmax
        have hq' : ∀ j, ⟪q, x j - x 4⟫ ≤ 0 := fun j => by rw [inner_sub_right]; exact sub_nonpos.2 (hq _ (mem j))
        exact cap_hidden (E := l) (F := n') (G := n) (p := x 2 - x 4) (q := x 1 - x 4) (r := x 0 - x 4) (on hl 2 4) (on hl 1 4) (off hl 0 4) (on hn' 2 4) (off hn' 1 4) (on hn' 0 4)
          (off hn 2 4) (on hn 1 4) (on hn 0 4) (by rw [iv']; exact a1) (by rw [iv']; exact a3) (by rw [iv']; exact a2) q0 qv (hq' 2) (hq' 1) (hq' 0)
    · exact good 5 k5.le w5 e5
    · exact good 6 k6.le w6 e6

/-! ### The other sides of the base -/

/-- The rotation that takes the side `12` of the base to `23`. -/
def rot : Equiv.Perm (Fin 7) := ⟨![0, 2, 3, 1, 5, 6, 4], ![0, 3, 1, 2, 6, 4, 5], by decide, by decide⟩

theorem outline_comp {π : Equiv.Perm (Fin 7)} {k : ℕ} {r r' : Fin (k + 1) → Fin 7} (h : HasOutline x u r') (e : ∀ i, π (r i) = r' i) : HasOutline (x ∘ π) u r := by
  refine ⟨h.1, fun i => ?_⟩
  obtain ⟨m, a1, a2, a3⟩ := h.2 i
  refine ⟨m, a1, by simpa [e] using a2, fun j j1 j2 => ?_⟩
  have := a3 (π j) (by rw [← e]; exact π.injective.ne j1) (by rw [← e]; exact π.injective.ne j2)
  simpa [e] using this

end

end Minimality.WideAngle

namespace MinimalityExtra

open Minimality.WideAngle Minimality.TricappedViews

theorem oppositeQuadrantsAtDiagonalIsLocallyRupert : OppositeQuadrantsAtDiagonalIsLocallyRupert :=
  fun _ _ _ _ _ ha hb hu du dw wu hoff h => quadrants ha hb hu du dw wu hoff fun v hv va vb ⟨_, m0, mu, hm⟩ =>
    (h v hv va vb).resolve_left fun ⟨_, ht⟩ => not_extreme ht m0 mu hm

theorem pentagonWithLevelSideAndAcuteAnglesIsLocallyRupert : PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert := pentagonAcute

theorem tricappedNopertsHaveAWideAngleInAPentagon : TricappedNopertsHaveAWideAngleInAPentagon := by
  intro x h hL s hs
  replace h : Solid x := h
  have im : ∀ π : Equiv.Perm (Fin 7), ¬ IsLocallyRupert (univ.image (x ∘ π)) := fun π => by rwa [← image_image, image_univ_equiv]
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact fun u h1 h2 ho => wide h hL h1 h2 ho
  · intro u h1 h2 ho
    have ho' : HasOutline (x ∘ rot) u ![1, 2, 5, 0, 6] := outline_comp (r' := ![2, 3, 6, 0, 4]) ho (by decide +kernel)
    exact wide (x := x ∘ rot) (h.comp rot (by decide +kernel)) (im rot) h1 h2 ho'
  · intro u h1 h2 ho
    have ho' : HasOutline (x ∘ Minimality.TricappedViews.s23) u ![1, 2, 5, 0, 6] := outline_comp (r' := ![1, 3, 5, 0, 4]) ho (by decide +kernel)
    exact wide (x := x ∘ Minimality.TricappedViews.s23) h.s23 (im Minimality.TricappedViews.s23) h1 h2 ho'

theorem tricappedNopertsHaveAWideAngleIfBaseIsHidden : TricappedNopertsHaveAWideAngleIfBaseIsHidden := by
  intro x h hL s hs
  replace h : Solid x := h
  have im : ∀ π : Equiv.Perm (Fin 7), ¬ IsLocallyRupert (univ.image (x ∘ π)) := fun π => by rwa [← image_image, image_univ_equiv]
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact fun u m l n n' h1 h2 h4 hm hl hn hn' mu hc => wideHidden h hL h1 h2 h4 hm hl hn hn' mu hc
  · intro u m l n n' h1 h2 h4 hm hl hn hn' mu hc
    obtain ⟨j, j1, j2, hj⟩ := wideHidden (h.comp rot (by decide +kernel)) (im _) h1 h2 h4 (outer_perm rot hm) (outer_perm rot hl) (outer_perm rot hn) (outer_perm rot hn') mu hc
    exact ⟨rot j, rot.injective.ne j1, rot.injective.ne j2, hj⟩
  · intro u m l n n' h1 h2 h4 hm hl hn hn' mu hc
    obtain ⟨j, j1, j2, hj⟩ := wideHidden h.s23 (im Minimality.TricappedViews.s23) h1 h2 h4 (outer_perm _ hm) (outer_perm _ hl) (outer_perm _ hn) (outer_perm _ hn') mu hc
    exact ⟨Minimality.TricappedViews.s23 j, Minimality.TricappedViews.s23.injective.ne j1, Minimality.TricappedViews.s23.injective.ne j2, hj⟩

end MinimalityExtra
