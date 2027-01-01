module

public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.TricappedChordRow
public import MinimalityExtra.TricappedMasterRows
public import MinimalityExtra.ViewAlongAHubEdge
public import MinimalityExtra.TricappedLevelViews
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# A shear and a rotation that open an outline, and tetrahedra with three caps

Any solid:
* `motion_of_ccw`: a rigid motion whose velocities point inwards at both ends of every side of the outline. Points inside the outline need no condition.
* `motion_of_ccw_translation`: at some sides the velocities may be parallel to the side, if one translation moves all these sides inwards.
* `shearAndRotation`: the motion with two parameters, a level `H₀` and a rate `ω`. In the basis `x₀`, `y₀` of the screen the velocities are `velU`, `velV`: the shear
  `(h - H₀, 0)` by the heights, and a rotation that fixes `x₀`.

A tetrahedron with three caps, in the letters of `TricappedRowsOfSixNumberings`:
* `isLocallyRupert_of_shearOpens`: the view `(1 - α) (x 2 - x 0) + α (x 3 - x 0)` with the outline `2 5 3 6 1 4`, for any `α` between 0 and 1. `ShearOpens` are ten
  inequalities, linear in `H₀` and `ω`.
* `isLocallyRupert_of_scalar_test`: the choice `α = (1 - q) d₁`. Then `H₀` can be eliminated, and four lower bounds are less than six upper bounds for one number `R`.
* `isLocallyRupert_of_quadrilateral0236`: the quadrilateral of the hub, two corners and a cap, in a view with two free coefficients.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace MinimalityExtra.ShearAndRotation

open MinimalityExtra.LeverPentagon (S Ccw index_ne cramer4 ccw_or)

/-! ### Any solid -/

section general

variable {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n}

theorem det3_same (a b c : ℝ³) : Minimality.det3 a b c = det3 a b c := by
  simp only [MinimalityExtra.det3, Minimality.det3_expand]

/-- If a direction `m` of the screen is not positive at the two sides `a`, `b` of an angle, then it is negative inside the angle. -/
theorem neg_inside {a b c u m : ℝ³} (mu : ⟪m, u⟫ = 0) (hm : m ≠ 0) (ab : 0 < det3 a b u) (ac : 0 < det3 a c u) (cb : 0 < det3 c b u)
    (ma : ⟪m, a⟫ ≤ 0) (mb : ⟪m, b⟫ ≤ 0) : ⟪m, c⟫ < 0 := by
  have R := congrArg (fun z => ⟪m, z⟫) (cramer4 a b c u)
  have e1 : det3 b c u = -det3 c b u := by simp only [det3]; ring
  have e2 : det3 c a u = -det3 a c u := by simp only [det3]; ring
  simp only [inner_add_right, real_inner_smul_right, mu, e1, e2] at R
  have h1 := mul_nonpos_of_nonneg_of_nonpos cb.le ma
  have h2 := mul_nonpos_of_nonneg_of_nonpos ac.le mb
  by_contra hc
  have h3 := mul_nonneg ab.le (not_lt.1 hc)
  have a0 : ⟪m, a⟫ = 0 := (mul_eq_zero.1 (show det3 c b u * ⟪m, a⟫ = 0 by linarith)).resolve_left cb.ne'
  have b0 : ⟪m, b⟫ = 0 := (mul_eq_zero.1 (show det3 a c u * ⟪m, b⟫ = 0 by linarith)).resolve_left ac.ne'
  apply hm
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at a0 b0 mu
  ext i
  refine (mul_eq_zero.1 (show det3 a b u * m i = 0 from ?_)).resolve_left ab.ne'
  fin_cases i <;> simp only [det3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (b 1 * u 2 - b 2 * u 1) * a0 + (u 1 * a 2 - u 2 * a 1) * b0 + (a 1 * b 2 - a 2 * b 1) * mu
  · linear_combination (b 2 * u 0 - b 0 * u 2) * a0 + (u 2 * a 0 - u 0 * a 2) * b0 + (a 2 * b 0 - a 0 * b 2) * mu
  · linear_combination (b 0 * u 1 - b 1 * u 0) * a0 + (u 0 * a 1 - u 1 * a 0) * b0 + (a 0 * b 1 - a 1 * b 0) * mu

/-- **A rigid motion that opens an outline.** At both ends of every side of the outline the velocity points to the inner side. Nothing is asked of the
points inside the outline. -/
theorem motion_of_ccw (hk : 2 ≤ k) (hr : Function.Injective r) {u ω τ : ℝ³} (hC : Ccw x u r)
    (h : ∀ i, 0 < det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x (r i)) + τ) u ∧
      0 < det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x (r (i + 1))) + τ) u) : Minimality.HasInwardMotion (univ.image x) := by
  have prev : ∀ i : Fin (k + 1), ∃ j, i = j + 1 := fun i => ⟨i - 1, by abel⟩
  have ang : ∀ j : Fin (k + 1), 0 < det3 (x (r (j + 1 + 1)) - x (r (j + 1))) (x (r j) - x (r (j + 1))) u := fun j =>
    hC (j + 1) (r j) (hr.ne (index_ne hk j).1) (hr.ne (index_ne hk j).2)
  have hu : u ≠ 0 := by rintro rfl; have := ang 0; simp [det3] at this
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
  refine Minimality.EdgeShadow.hasInwardMotion_of_normals (ω := ω) (τ := τ) hu (mem (r (0 + 1))) (mem (r (0 + 1 + 1))) (mem (r 0))
    (by rw [det3_same]; exact (ang 0).ne') fun y hy m hm hmu hmax => ?_
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  by_cases hj : ∃ i, r i = j
  · obtain ⟨i, rfl⟩ := hj
    obtain ⟨i, rfl⟩ := prev i
    refine neg_inside hmu hm0 (ang i) (h (i + 1)).1 ?_ ?_ ?_
    · refine lt_of_lt_of_eq (h i).2 ?_
      simp only [det3, PiLp.sub_apply]; ring
    · rw [inner_sub_right]; linarith [hmax _ (mem (r (i + 1 + 1)))]
    · rw [inner_sub_right]; linarith [hmax _ (mem (r i))]
  · push Not at hj
    exfalso
    obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin (k + 1))) (fun i => ⟪m, x (r i)⟫) ⟨0, mem_univ _⟩
    obtain ⟨i, rfl⟩ := prev i
    have t := neg_inside (c := x j - x (r (i + 1))) hmu hm0 (ang i) (hC (i + 1) j (hj _).symm (hj _).symm) (by
      refine lt_of_lt_of_eq (hC i j (hj _).symm (hj _).symm) ?_
      simp only [S, det3, PiLp.sub_apply]; ring) (by rw [inner_sub_right]; linarith [hi (i + 1 + 1) (mem_univ _)])
      (by rw [inner_sub_right]; linarith [hi i (mem_univ _)])
    rw [inner_sub_right] at t
    linarith [hmax _ (mem (r (i + 1)))]

/-- **An outline that opens after a small translation.** At an end of a side the velocity may be parallel to the side, if the translation `t` moves that side
inwards. -/
theorem motion_of_ccw_translation (hk : 2 ≤ k) (hr : Function.Injective r) {u ω τ t : ℝ³} (hC : Ccw x u r)
    (h : ∀ i, ∀ v, v = r i ∨ v = r (i + 1) → 0 < det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + τ) u ∨
      (det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + τ) u = 0 ∧ 0 < det3 (x (r (i + 1)) - x (r i)) t u)) :
    Minimality.HasInwardMotion (univ.image x) := by
  have split : ∀ (a v : ℝ³) (ε : ℝ), det3 a (Minimality.cross ω v + (τ + ε • t)) u = det3 a (Minimality.cross ω v + τ) u + ε * det3 a t u := fun a v ε => by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have one : ∀ i, ∀ v, v = r i ∨ v = r (i + 1) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + (τ + ε • t)) u := by
    intro i v hv
    rcases h i v hv with p | ⟨p, q⟩
    · have c : ContinuousAt (fun ε : ℝ => det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + τ) u + ε * det3 (x (r (i + 1)) - x (r i)) t u) 0 := by
        fun_prop
      filter_upwards [(c.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (show 0 < _ by simpa using p))] with ε hε
      rw [split]; exact hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [split, p, zero_add]; exact mul_pos hε q
  obtain ⟨ε, hε⟩ := (eventually_all.2 fun i => (one i _ (Or.inl rfl)).and (one i _ (Or.inr rfl))).exists
  exact motion_of_ccw hk hr hC hε

/-! ### The shear and the rotation

`a₀`, `b₀`, `c₀`, `d₀`, `e₀`, `f₀` are the products `x₀ x₀`, `x₀ z`, `z z`, `x₀ y₀`, `y₀ z`, `y₀ y₀` of the two directions `x₀`, `y₀` of the screen and the view `z`. -/

/-- The first coordinate of the velocity of a point with the coordinates `Y`, `Z` and the height `h`: a shear along `x₀` by the heights over the level `H₀`, and a rotation by `ω` that fixes `x₀`. -/
noncomputable def velU (a₀ b₀ c₀ d₀ e₀ f₀ H₀ ω h Y Z : ℝ) : ℝ :=
  h - H₀ + ω * ((b₀ * f₀ - d₀ * e₀) / (a₀ * c₀ - b₀ ^ 2) * Y + (c₀ * d₀ - b₀ * e₀) / (a₀ * c₀ - b₀ ^ 2) * Z)

/-- The second coordinate of this velocity. -/
noncomputable def velV (a₀ b₀ c₀ d₀ e₀ ω Y Z : ℝ) : ℝ := ω * ((a₀ * e₀ - b₀ * d₀) / (a₀ * c₀ - b₀ ^ 2) * Y - Z)

/-- These are the velocities of a rotation about `x o` with a translation. -/
theorem velocities {a₀ b₀ c₀ d₀ e₀ f₀ : ℝ} (hN : a₀ * c₀ - b₀ ^ 2 ≠ 0) (H₀ ω g X Y Z : ℝ) :
    (g - H₀) - (-1 + ω * d₀ / (a₀ * c₀ - b₀ ^ 2)) * (X * b₀ + Y * e₀ - Z * c₀) - (-(ω * b₀) / (a₀ * c₀ - b₀ ^ 2)) * (X * d₀ + Y * f₀ - Z * e₀) =
      velU a₀ b₀ c₀ d₀ e₀ f₀ H₀ ω (g + (X * b₀ + Y * e₀ - Z * c₀)) Y Z ∧
    0 + (ω * a₀ / (a₀ * c₀ - b₀ ^ 2)) * (X * b₀ + Y * e₀ - Z * c₀) + (-(ω * b₀) / (a₀ * c₀ - b₀ ^ 2)) * (X * a₀ + Y * d₀ - Z * b₀) =
      velV a₀ b₀ c₀ d₀ e₀ ω Y Z := by
  constructor
  · unfold velU; field_simp; ring
  · unfold velV; field_simp; ring

theorem gram_ne {P Q u : ℝ³} (h : Minimality.det3 P Q u ≠ 0) : ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 ≠ 0 := by
  have e : ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 = ⟪Minimality.cross u P, Minimality.cross u P⟫ := by
    simp only [Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e]
  refine (real_inner_self_pos.2 fun h0 => h ?_).ne'
  have : Minimality.det3 P Q u = ⟪Minimality.cross u P, Q⟫ := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [this, h0, inner_zero_left]

/-- **The shear and the rotation.** `r` is the outline of the solid along `z`, and `X`, `Y`, `-Z` are the coordinates of its corners in the basis `x₀`, `y₀`, `z`, from a point `x o`. The
heights along `z` are `h`, up to a constant. The motion has the velocities `velU`, `velV` on the screen. On all sides except the side `p`, they point to the inner side at
both ends. The side `p` goes in the direction `x₀`, and the velocities at its ends are parallel to `x₀`. Then the solid is locally Rupert. (`turn` says that `r` goes around the
shadow in the positive direction, if the first axis is `x₀` and the second is `y₀`.)

Why: A small translation along `y₀` moves also the side `p` inwards. -/
theorem shearAndRotation (hk : 2 ≤ k) (hr : Function.Injective r) {z x₀ y₀ : ℝ³} (hO : HasOutline x z r) (o : Fin n) (X Y Z h : Fin n → ℝ) (c H₀ ω : ℝ)
    (hS : ∀ i, x (r i) - x o = X (r i) • x₀ + Y (r i) • y₀ - Z (r i) • z) (hh : ∀ i, ⟪z, x (r i)⟫ = c + h (r i))
    (turn : ∃ i j, 0 < (X (r (i + 1)) - X (r i)) * (Y (r j) - Y (r i)) - (Y (r (i + 1)) - Y (r i)) * (X (r j) - X (r i)))
    (p : Fin (k + 1)) :
    let U := fun v => velU ⟪x₀, x₀⟫ ⟪x₀, z⟫ ⟪z, z⟫ ⟪x₀, y₀⟫ ⟪y₀, z⟫ ⟪y₀, y₀⟫ H₀ ω (h v) (Y v) (Z v)
    let V := fun v => velV ⟪x₀, x₀⟫ ⟪x₀, z⟫ ⟪z, z⟫ ⟪x₀, y₀⟫ ⟪y₀, z⟫ ω (Y v) (Z v)
    (∀ i, i ≠ p → ∀ v, v = r i ∨ v = r (i + 1) → 0 < (X (r (i + 1)) - X (r i)) * V v - (Y (r (i + 1)) - Y (r i)) * U v) →
    X (r p) < X (r (p + 1)) → Y (r (p + 1)) = Y (r p) → V (r p) = 0 → V (r (p + 1)) = 0 → IsLocallyRupert (univ.image x) := by
  intro U V hin pX pY V0 V1
  -- `σ z` is the side from which the outline is counterclockwise
  obtain ⟨σ, hC⟩ : ∃ σ : ℝ, Ccw x (σ • z) r := by
    rcases ccw_or hk hr hO with h | h
    exacts [⟨1, by rwa [one_smul]⟩, ⟨-1, by rwa [neg_smul, one_smul]⟩]
  have sm : ∀ a b : ℝ³, det3 a b (σ • z) = σ * Minimality.det3 a b z := fun a b => by
    rw [det3_same]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have dif : ∀ i j, x (r j) - x (r i) = (X (r j) - X (r i)) • x₀ + (Y (r j) - Y (r i)) • y₀ + (Z (r i) - Z (r j)) • z := fun i j => by
    rw [← sub_sub_sub_cancel_right (x (r j)) (x (r i)) (x o), hS, hS]; module
  have D0 : 0 < σ * Minimality.det3 x₀ y₀ z := by
    obtain ⟨i, j, hij⟩ := turn
    have j1 : j ≠ i := by rintro rfl; simp at hij
    have j2 : j ≠ i + 1 := by rintro rfl; linarith
    have := hC i (r j) (hr.ne j1) (hr.ne j2)
    rw [S, sm, dif i (i + 1), dif i j, ShearInThePentagon.det_screen] at this
    exact pos_of_mul_pos_right (this.trans_eq (by ring)) hij.le
  have hN := gram_ne (P := x₀) (Q := y₀) (u := z) (fun h => by rw [h, mul_zero] at D0; exact lt_irrefl _ D0)
  obtain ⟨M, hM⟩ : ∃ M, M = -1 + ω * ⟪x₀, y₀⟫ / (⟪x₀, x₀⟫ * ⟪z, z⟫ - ⟪x₀, z⟫ ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = -(ω * ⟪x₀, z⟫) / (⟪x₀, x₀⟫ * ⟪z, z⟫ - ⟪x₀, z⟫ ^ 2) := ⟨_, rfl⟩
  obtain ⟨b2, hb⟩ : ∃ b2, b2 = ω * ⟪x₀, x₀⟫ / (⟪x₀, x₀⟫ * ⟪z, z⟫ - ⟪x₀, z⟫ ^ 2) := ⟨_, rfl⟩
  obtain ⟨a1, ha⟩ : ∃ a1, a1 = ⟪z, x o⟫ - c - H₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (-b2) • Minimality.cross y₀ z + (-M) • Minimality.cross z x₀ + s • Minimality.cross x₀ y₀ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (a1 • x₀ + (0 : ℝ) • y₀) - Minimality.cross w (x o) := ⟨_, rfl⟩
  have vel : ∀ i j l, det3 (x (r j) - x (r i)) (Minimality.cross w (x (r l)) + τ) (σ • z) =
      σ * Minimality.det3 x₀ y₀ z * ((X (r j) - X (r i)) * V (r l) - (Y (r j) - Y (r i)) * U (r l)) := by
    intro i j l
    have e0 : Minimality.cross w (x (r l)) + τ = Minimality.cross w (x (r l) - x o) + (a1 • x₀ + (0 : ℝ) • y₀) := by
      rw [ShearInThePentagon.cross_minus, hτ]; abel
    obtain ⟨e1, e2⟩ := ShearInThePentagon.velocity x₀ y₀ z (x (r l) - x o) a1 b2 s M 0
    rw [← hw] at e1 e2
    have i1 : ⟪x (r l) - x o, z⟫ = X (r l) * ⟪x₀, z⟫ + Y (r l) * ⟪y₀, z⟫ - Z (r l) * ⟪z, z⟫ := by
      rw [hS, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have i2 : ⟪y₀, x (r l) - x o⟫ = X (r l) * ⟪x₀, y₀⟫ + Y (r l) * ⟪y₀, y₀⟫ - Z (r l) * ⟪y₀, z⟫ := by
      rw [hS, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm x₀ y₀]
    have i3 : ⟪x₀, x (r l) - x o⟫ = X (r l) * ⟪x₀, x₀⟫ + Y (r l) * ⟪x₀, y₀⟫ - Z (r l) * ⟪x₀, z⟫ := by
      rw [hS, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have eh : h (r l) = (⟪z, x o⟫ - c) + (X (r l) * ⟪x₀, z⟫ + Y (r l) * ⟪y₀, z⟫ - Z (r l) * ⟪z, z⟫) := by
      have := hh l
      rw [← i1, real_inner_comm z, inner_sub_right]; linarith
    obtain ⟨k1, k2⟩ := velocities (f₀ := ⟪y₀, y₀⟫) (d₀ := ⟪x₀, y₀⟫) (e₀ := ⟪y₀, z⟫) hN H₀ ω (⟪z, x o⟫ - c) (X (r l)) (Y (r l)) (Z (r l))
    rw [← eh, ← hM, ← hs, ← ha, ← i1, ← i2] at k1
    rw [← hb, ← hs, ← i1, ← i3] at k2
    rw [k1] at e1
    rw [k2] at e2
    have flip : ∀ w : ℝ³, Minimality.det3 y₀ w z = -Minimality.det3 w y₀ z := fun w => by
      simp only [det3_same, det3]; ring
    rw [sm, dif i j, ShearInThePentagon.det_screen_left, e0, flip, e1, e2]; ring
  have tr : ∀ i j, det3 (x (r j) - x (r i)) y₀ (σ • z) = σ * Minimality.det3 x₀ y₀ z * (X (r j) - X (r i)) := fun i j => by
    rw [sm, dif i j, ShearInThePentagon.det_screen_left]; simp only [det3_same, det3]; ring
  refine (motion_of_ccw_translation hk hr (ω := w) (τ := τ) (t := y₀) hC fun i v hv => ?_).isLocallyRupert
  by_cases hi : i = p
  · subst hi
    refine Or.inr ⟨?_, by rw [tr]; exact mul_pos D0 (sub_pos.2 pX)⟩
    rcases hv with rfl | rfl
    · rw [vel, V0, pY]; ring
    · rw [vel, V1, pY]; ring
  · refine Or.inl ?_
    have := hin i hi v hv
    rcases hv with rfl | rfl <;> rw [vel] <;> exact mul_pos D0 this

end general

end MinimalityExtra.ShearAndRotation

namespace Minimality.TricappedRows

open MinimalityExtra.ShearAndRotation
open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! ### A tetrahedron with three caps: coordinates -/

/-- The numbers of a solid are positive, without conditions on the shape. -/
theorem Model.numbers_pos (M : Model x L) : Pos L := by
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have p1 := H.ci.D0
  have p2 := H.cj.D0
  have p3 := H.ck.D0
  simp only [D, ← a1, ← a2, ← a3, ← a4, ← a5, ← a6, ← a7, ← a8, ← a9] at p1 p2 p3
  have d1 : 0 < L.d1 := a1 ▸ H.ci.d0
  have d2 : 0 < L.d2 := a4 ▸ H.cj.d0
  have d3 : 0 < L.d3 := a7 ▸ H.ck.d0
  have b21 : 0 < L.b21 := a5 ▸ H.cj.b0
  have b31 : 0 < L.b31 := a8 ▸ H.ck.b0
  exact ⟨d1, d2, d3, b21, b31, a9 ▸ H.ck.b1, div_pos p1 d1, div_pos p2 b21, div_pos p3 b31⟩

/-- The caps in the basis of the edges at the hub. -/
theorem Model.cap_points (M : Model x L) :
    x 5 - x 0 = U x (-1 / L.lam) (L.p / L.lam) (L.q / L.lam) ∧ x 6 - x 0 = U x (1 / L.mu) (-L.s / L.mu) (L.s * L.r / L.mu) ∧
      x 4 - x 0 = U x (1 / L.om) (L.k / L.om) (-L.t / L.om) := by
  have P := M.numbers_pos
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  have D1 : L.D1 ≠ 0 := fun h => P.lam.ne' (by rw [Letters.lam, h, zero_div])
  have D2 : L.D2 ≠ 0 := fun h => P.mu.ne' (by rw [Letters.mu, h, zero_div])
  have D3 : L.D3 ≠ 0 := fun h => P.om.ne' (by rw [Letters.om, h, zero_div])
  have h1 := P.d1.ne'
  have h2 := P.d2.ne'
  have h3 := P.b21.ne'
  have h4 := P.b31.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : L.D1 • (x 5 - x 0) = U x (-L.d1) L.b12 L.b13 := by
      unfold Letters.D1 U; linear_combination (norm := module) -k1
    rw [← inv_smul_smul₀ D1 (x 5 - x 0), e]
    unfold U Letters.lam Letters.p Letters.q
    match_scalars <;> field_simp
  · have e : L.D2 • (x 6 - x 0) = U x L.b21 (-L.d2) L.b23 := by
      unfold Letters.D2 U; linear_combination (norm := module) -k2
    rw [← inv_smul_smul₀ D2 (x 6 - x 0), e]
    unfold U Letters.mu Letters.s Letters.r
    match_scalars <;> field_simp
  · have e : L.D3 • (x 4 - x 0) = U x L.b31 L.b32 (-L.d3) := by
      unfold Letters.D3 U; linear_combination (norm := module) -k3
    rw [← inv_smul_smul₀ D3 (x 4 - x 0), e]
    unfold U Letters.om Letters.k Letters.t
    match_scalars <;> field_simp

/-- The first axis of the screen, `x 5 - x 2`. -/
noncomputable def shx (L : Letters) : ℝ × ℝ × ℝ := (-1 / L.lam, L.p / L.lam - 1, L.q / L.lam)
/-- The second axis of the screen, `x 3 - x 5`. -/
noncomputable def shy (L : Letters) : ℝ × ℝ × ℝ := (1 / L.lam, -(L.p / L.lam), 1 - L.q / L.lam)
/-- The view, from `x 2 - x 0` to `x 3 - x 0`. -/
def shz (α : ℝ) : ℝ × ℝ × ℝ := (0, 1 - α, α)

/-- The first coordinates of the vertices on the screen, from `x 2`. -/
noncomputable def shX (L : Letters) (α : ℝ) : Fin 7 → ℝ :=
  ![α, L.q - L.lam + L.dlt * α, 0, 1, (L.q - L.lam + L.dlt * α - L.t + L.tau * α) / L.om, 1, (L.q - L.lam + L.dlt * α + L.s * L.r + L.gee * α) / L.mu]
/-- The second coordinates. -/
noncomputable def shY (L : Letters) (α : ℝ) : Fin 7 → ℝ :=
  ![α, L.q + L.dlt * α, 0, 1, (L.q + L.dlt * α - L.t + L.tau * α) / L.om, 0, (L.q + L.dlt * α + L.s * L.r + L.gee * α) / L.mu]
/-- The coordinates along `-z`. -/
noncomputable def shZ (L : Letters) : Fin 7 → ℝ := ![1, L.dlt, 0, 0, (L.dlt + L.tau) / L.om, 0, (L.dlt + L.gee) / L.mu]

theorem Model.screen (M : Model x L) (α : ℝ) (i : Fin 7) :
    x i - x 2 = shX L α i • (x 5 - x 2) + shY L α i • (x 3 - x 5) - shZ L i • U x 0 (1 - α) α := by
  have P := M.numbers_pos
  obtain ⟨c5, c6, c4⟩ := M.cap_points
  have h1 := P.lam.ne'
  have h2 := P.mu.ne'
  have h3 := P.om.ne'
  have e1 : L.dlt = L.lam - L.p - L.q + 1 := by
    have := P.d1.ne'
    unfold Letters.dlt Letters.lam Letters.D1 Letters.p Letters.q; field_simp; ring
  have e2 : L.gee = L.mu - (1 - L.s + L.s * L.r) := by rw [mu_eq P]; unfold Letters.gee Letters.c; ring
  have e3 : L.tau = L.om - (1 + L.k - L.t) := by rw [om_eq P]; unfold Letters.tau Letters.K; ring
  have s52 : x 5 - x 2 = U x (-1 / L.lam) (L.p / L.lam) (L.q / L.lam) - (x 2 - x 0) := by rw [← c5]; abel
  have s35 : x 3 - x 5 = (x 3 - x 0) - U x (-1 / L.lam) (L.p / L.lam) (L.q / L.lam) := by rw [← c5]; abel
  have s : ∀ i, x i - x 2 = (x i - x 0) - (x 2 - x 0) := fun i => by abel
  rw [s52, s35]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, shX, shY, shZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [s 0]; unfold U; match_scalars <;> field_simp <;> ring
  · rw [s 1, e1]; unfold U; match_scalars <;> field_simp <;> ring
  · unfold U; match_scalars <;> field_simp <;> ring
  · rw [s 3]; unfold U; match_scalars <;> field_simp <;> ring
  · rw [s 4, c4, e1, e3]; unfold U; match_scalars <;> field_simp <;> ring
  · rw [← s52]; module
  · rw [s 6, c6, e1, e2]; unfold U; match_scalars <;> field_simp <;> ring

theorem Model.axes (M : Model x L) : x 5 - x 2 = U x (shx L).1 (shx L).2.1 (shx L).2.2 ∧ x 3 - x 5 = U x (shy L).1 (shy L).2.1 (shy L).2.2 := by
  obtain ⟨c5, -, -⟩ := M.cap_points
  constructor
  · rw [show x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) by abel, c5]; simp only [U, shx]; module
  · rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, c5]; simp only [U, shy]; module

/-! ### The outline -/

/-- The outline `2 5 3 6 1 4`. The base and the outer faces are visible, and the six faces at the hub are hidden. -/
theorem outline253614 {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³} (hS : Solid x) (F : Frame x d b e f g) (e0 : ⟪e, u⟫ = 0)
    (f0 : 0 < ⟪f, u⟫) (g0 : 0 < ⟪g, u⟫) (h2 : ⟪f, u⟫ < d 2 * (⟪f, u⟫ + ⟪g, u⟫)) (h3 : ⟪g, u⟫ < d 3 * (⟪f, u⟫ + ⟪g, u⟫)) :
    HasOutline x u ![2, 5, 3, 6, 1, 4] := by
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, n7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K7, K70, k7⟩ := s7 _ n7
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have ci := F.T.ci
  have cj := F.T.cj
  have ck := F.T.ck
  have p2 : ⟪m2, u⟫ < 0 := by rw [k2, e0]; linarith [mul_pos K20 (mul_pos ci.d0 f0)]
  have p3 : ⟪m3, u⟫ < 0 := by rw [k3, e0]; linarith [mul_pos K30 (mul_pos ci.d0 g0)]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4, e0]; linarith [mul_pos K40 (mul_pos cj.b0 f0)]
  have p5 : ⟪m5, u⟫ < 0 := by rw [k5]; linarith [mul_pos K50 (mul_pos cj.d0 g0), mul_pos K50 (mul_pos cj.b1 f0)]
  have p6 : ⟪m6, u⟫ < 0 := by rw [k6, e0]; linarith [mul_pos K60 (mul_pos ck.b0 g0)]
  have p7 : ⟪m7, u⟫ < 0 := by rw [k7]; linarith [mul_pos K70 (mul_pos ck.d0 f0), mul_pos K70 (mul_pos ck.b1 g0)]
  have p8 : 0 < ⟪m8, u⟫ := by rw [k8, e0]; linarith [mul_pos K80 (mul_pos ci.d0 (add_pos f0 g0))]
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9, E2, e0]; linarith [mul_pos K90 (sub_pos.2 h2)]
  have p10 : 0 < ⟪m10, u⟫ := by rw [k10, e0]; linarith [mul_pos K100 (sub_pos.2 h3)]
  refine ⟨by rintro rfl; simp at p8, fun l => ?_⟩
  fin_cases l
  exacts [side n8 n3 p8 p3 2 5, side n8 n2 p8 p2 5 3, side n9 n4 p9 p4 3 6, side n9 n5 p9 p5 6 1, side n10 n7 p10 p7 1 4, side n10 n6 p10 p6 4 2]

/-! ### The motion -/

/-- The velocity of the vertex `i` in the direction `x 5 - x 2`. It is affine in the level `H₀` and in `ω`. -/
noncomputable def shU (L : Letters) (α H₀ ω : ℝ) (i : Fin 7) : ℝ :=
  velU (L.dot (shx L) (shx L)) (L.dot (shx L) (shz α)) (L.dot (shz α) (shz α)) (L.dot (shx L) (shy L)) (L.dot (shy L) (shz α)) (L.dot (shy L) (shy L))
    H₀ ω (L.h 0 (1 - α) α i) (shY L α i) (shZ L i)
/-- The velocity of the vertex `i` in the direction `x 3 - x 5`. -/
noncomputable def shV (L : Letters) (α ω : ℝ) (i : Fin 7) : ℝ :=
  velV (L.dot (shx L) (shx L)) (L.dot (shx L) (shz α)) (L.dot (shz α) (shz α)) (L.dot (shx L) (shy L)) (L.dot (shy L) (shz α)) ω (shY L α i) (shZ L i)

/-- The velocity of `v` points to the inner side of the side from `i` to `j`. -/
def Inward (L : Letters) (α H₀ ω : ℝ) (i j v : Fin 7) : Prop :=
  0 < (shX L α j - shX L α i) * shV L α ω v - (shY L α j - shY L α i) * shU L α H₀ ω v

/-- **The ten inequalities**, linear in `H₀` and `ω`: both ends of all sides of `2 5 3 6 1 4` except `2 5` move inwards. -/
structure ShearOpens (L : Letters) (α H₀ ω : ℝ) : Prop where
  a53 : Inward L α H₀ ω 5 3 5
  b53 : Inward L α H₀ ω 5 3 3
  a36 : Inward L α H₀ ω 3 6 3
  b36 : Inward L α H₀ ω 3 6 6
  a61 : Inward L α H₀ ω 6 1 6
  b61 : Inward L α H₀ ω 6 1 1
  a14 : Inward L α H₀ ω 1 4 1
  b14 : Inward L α H₀ ω 1 4 4
  a42 : Inward L α H₀ ω 4 2 4
  b42 : Inward L α H₀ ω 4 2 2

/-- **The shear and the rotation for a tetrahedron with three caps.** Look along `(1 - α) (x 2 - x 0) + α (x 3 - x 0)`, and let the ten inequalities hold for some
level `H₀` and some `ω`. Then the solid is locally Rupert. -/
theorem isLocallyRupert_of_shearOpens (M : Model x L) {α H₀ ω : ℝ} (α0 : 0 < α) (α1 : α < 1) (h2 : 1 - α < L.d2) (h3 : α < L.d3)
    (H : ShearOpens L α H₀ ω) : IsLocallyRupert (univ.image x) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a4, -, -⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, -, -⟩ := numbers F.T.rot M.k3
  have ip : ∀ m : ℝ³, ⟪m, U x 0 (1 - α) α⟫ = (1 - α) * ⟪m, x 2 - x 0⟫ + α * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [U, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have ue : ⟪e, U x 0 (1 - α) α⟫ = 0 := by rw [ip, F.e2, F.e3]; ring
  have uf : ⟪f, U x 0 (1 - α) α⟫ = 1 - α := by rw [ip, F.f2, F.f3]; ring
  have ug : ⟪g, U x 0 (1 - α) α⟫ = α := by rw [ip, F.g2, F.g3]; ring
  have O : HasOutline x (U x 0 (1 - α) α) ![2, 5, 3, 6, 1, 4] :=
    outline253614 M.solid F ue (by rw [uf]; linarith) (by rw [ug]; exact α0) (by rw [uf, ug, ← a4]; linarith) (by rw [uf, ug, ← a7]; linarith)
  obtain ⟨ax, ay⟩ := M.axes
  have g1 : ⟪x 5 - x 2, x 5 - x 2⟫ = L.dot (shx L) (shx L) := by rw [ax]; exact chordU_inner M _ _
  have g2 : ⟪x 5 - x 2, U x 0 (1 - α) α⟫ = L.dot (shx L) (shz α) := by rw [ax]; exact chordU_inner M _ (shz α)
  have g3 : ⟪U x 0 (1 - α) α, U x 0 (1 - α) α⟫ = L.dot (shz α) (shz α) := chordU_inner M (shz α) (shz α)
  have g4 : ⟪x 5 - x 2, x 3 - x 5⟫ = L.dot (shx L) (shy L) := by rw [ax, ay]; exact chordU_inner M _ _
  have g5 : ⟪x 3 - x 5, U x 0 (1 - α) α⟫ = L.dot (shy L) (shz α) := by rw [ay]; exact chordU_inner M _ (shz α)
  have g6 : ⟪x 3 - x 5, x 3 - x 5⟫ = L.dot (shy L) (shy L) := by rw [ay]; exact chordU_inner M _ _
  have R := shearAndRotation (k := 5) (by norm_num) (r := ![2, 5, 3, 6, 1, 4]) (by decide) O 2 (shX L α) (shY L α) (shZ L) (L.h 0 (1 - α) α)
    ⟪U x 0 (1 - α) α, x 0⟫ H₀ ω (fun i => M.screen α _) (fun i => M.level _ _ _ _) ⟨0, 2, by simp [shX, shY]⟩ 0
  simp only [g1, g2, g3, g4, g5, g6] at R
  refine R (fun i hi v hv => ?_) (by simp [shX]) (by simp [shY]) (by simp [velV, shY, shZ]) (by simp [velV, shY, shZ])
  fin_cases i
  · exact absurd rfl hi
  · rcases hv with rfl | rfl
    exacts [H.a53, H.b53]
  · rcases hv with rfl | rfl
    exacts [H.a36, H.b36]
  · rcases hv with rfl | rfl
    exacts [H.a61, H.b61]
  · rcases hv with rfl | rfl
    exacts [H.a14, H.b14]
  · rcases hv with rfl | rfl
    exacts [H.a42, H.b42]

/-- The same for the shapes of `Shape`, where the outline needs no further condition. -/
theorem isLocallyRupert_of_exists_shearOpens (M : Model x L) (S : Shape L) (H : ∃ α H₀ ω : ℝ, 0 < α ∧ α < 1 ∧ ShearOpens L α H₀ ω) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨α, H₀, ω, α0, α1, h⟩ := H
  exact isLocallyRupert_of_shearOpens M α0 α1 (by linarith [S.d2]) (by linarith [S.d3]) h

/-! ### The view in which `1` and `3` have the same second coordinate -/

/-- A level between finitely many lower and upper bounds. -/
theorem exists_between_bounds {m n : ℕ} {l : Fin (m + 1) → ℝ} {u : Fin (n + 1) → ℝ} (h : ∀ i j, l i < u j) : ∃ H, (∀ i, l i < H) ∧ ∀ j, H < u j := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ l ⟨0, mem_univ _⟩
  obtain ⟨j, -, hj⟩ := exists_min_image univ u ⟨0, mem_univ _⟩
  obtain ⟨H, h1, h2⟩ := exists_between (h i j)
  exact ⟨H, fun a => (hi a (mem_univ _)).trans_lt h1, fun a => h2.trans_le (hj a (mem_univ _))⟩

/-- The rate of the first coordinate under the rotation. -/
noncomputable def shT (L : Letters) (α : ℝ) (i : Fin 7) : ℝ :=
  let a₀ := L.dot (shx L) (shx L); let b₀ := L.dot (shx L) (shz α); let c₀ := L.dot (shz α) (shz α)
  let d₀ := L.dot (shx L) (shy L); let e₀ := L.dot (shy L) (shz α); let f₀ := L.dot (shy L) (shy L)
  (b₀ * f₀ - d₀ * e₀) / (a₀ * c₀ - b₀ ^ 2) * shY L α i + (c₀ * d₀ - b₀ * e₀) / (a₀ * c₀ - b₀ ^ 2) * shZ L i
/-- The rate of the second coordinate, with the opposite sign. -/
noncomputable def shN (L : Letters) (α : ℝ) (i : Fin 7) : ℝ :=
  let a₀ := L.dot (shx L) (shx L); let b₀ := L.dot (shx L) (shz α); let c₀ := L.dot (shz α) (shz α)
  let d₀ := L.dot (shx L) (shy L); let e₀ := L.dot (shy L) (shz α)
  shZ L i - (a₀ * e₀ - b₀ * d₀) / (a₀ * c₀ - b₀ ^ 2) * shY L α i

theorem shU_eq (L : Letters) (α H₀ ω : ℝ) (i : Fin 7) : shU L α H₀ ω i = L.h 0 (1 - α) α i - H₀ + ω * shT L α i := rfl
theorem shV_eq (L : Letters) (α ω : ℝ) (i : Fin 7) : shV L α ω i = -(ω * shN L α i) := by simp only [shV, velV, shN]; ring

/-- The slope of the two sides at `6`. -/
noncomputable def shE (L : Letters) (α : ℝ) : ℝ := (L.s - L.gee + L.gee * α) / L.mu

/-- The lower bounds for the level, from the sides `5 3` and `3 6`. -/
noncomputable def lowerBounds (L : Letters) (α R : ℝ) : Fin 4 → ℝ :=
  let h := L.h 0 (1 - α) α; let T := shT L α; let N := shN L α; let X := shX L α; let E := shE L α
  ![h 5 + R * (E * T 5), h 3 + R * (E * T 3), h 3 + R * (E * T 3 + (X 6 - 1) * N 3), h 6 + R * (E * T 6 + (X 6 - 1) * N 6)]
/-- The upper bounds for the level, from the sides `6 1`, `1 4` and `4 2`. -/
noncomputable def upperBounds (L : Letters) (α R : ℝ) : Fin 6 → ℝ :=
  let h := L.h 0 (1 - α) α; let T := shT L α; let N := shN L α; let X := shX L α; let Y := shY L α; let E := shE L α
  ![h 6 + R * (E * T 6 + (X 6 - X 1) * N 6), h 1 + R * (E * T 1 + (X 6 - X 1) * N 1),
    h 1 + R * (E * (T 1 + (X 1 - X 4) / (1 - Y 4) * N 1)), h 4 + R * (E * (T 4 + (X 1 - X 4) / (1 - Y 4) * N 4)),
    h 4 + R * (E * (T 4 + X 4 / Y 4 * N 4)), h 2 + R * (E * (T 2 + X 4 / Y 4 * N 2))]

/-- The coordinates in this view. -/
theorem level_values (P : Pos L) (h13 : L.b13 < L.d1) (h31 : L.d3 < L.b31) (d2 : 1 ≤ L.d2) (h1 : (1 - L.q) * L.d1 < 1) :
    let α := (1 - L.q) * L.d1
    0 < α ∧ shY L α 1 = 1 ∧ shY L α 6 = 1 + shE L α ∧ 0 < shE L α ∧ 0 < shY L α 4 ∧ shY L α 4 < 1 := by
  intro α
  have q1 : L.q < 1 := (div_lt_one P.d1).2 h13
  have t1 : L.t < 1 := (div_lt_one P.b31).2 h31
  have t0 : 0 < L.t := div_pos P.d3 P.b31
  have k0 : 0 < L.k := div_pos P.b32 P.b31
  have s0 : 0 < L.s := div_pos P.d2 P.b21
  have τ0 : 0 < L.tau := div_pos t0 P.d3
  have g0 : 0 < L.gee := div_pos s0 P.d2
  have g1 : L.gee ≤ L.s := div_le_self s0.le d2
  have α0 : 0 < α := mul_pos (sub_pos.2 q1) P.d1
  have α1 : α < 1 := h1
  have y1 : L.q + L.dlt * α = 1 := by
    have := P.d1.ne'
    simp only [α, Letters.dlt]; field_simp; ring
  have eμ := mu_eq P
  have eo := om_eq P
  have mμ := P.mu.ne'
  have τα := mul_pos τ0 α0
  have τα1 := mul_lt_mul_of_pos_left α1 τ0
  refine ⟨α0, y1, ?_, ?_, ?_, ?_⟩
  · show (L.q + L.dlt * α + L.s * L.r + L.gee * α) / L.mu = 1 + (L.s - L.gee + L.gee * α) / L.mu
    rw [y1, div_eq_iff mμ, add_mul, div_mul_cancel₀ _ mμ, one_mul]
    nth_rewrite 1 [eμ]
    unfold Letters.c Letters.gee; ring
  · exact div_pos (by linarith [mul_pos g0 α0]) P.mu
  · show 0 < (L.q + L.dlt * α - L.t + L.tau * α) / L.om
    rw [y1]; exact div_pos (by linarith) P.om
  · show (L.q + L.dlt * α - L.t + L.tau * α) / L.om < 1
    rw [y1, div_lt_one P.om, eo]
    change _ < 1 + L.k - L.t + L.tau
    linarith

/-- **The scalar test.** For `α = (1 - q) d₁` the points `1` and `3` have the same second coordinate, and the ten inequalities say that a level `H₀` lies between four lower and
six upper bounds, which are affine in one number `R`. -/
theorem isLocallyRupert_of_scalar_test (M : Model x L) (h13 : L.b13 < L.d1) (h31 : L.d3 < L.b31) (d2 : 1 ≤ L.d2) (d3 : 1 ≤ L.d3)
    (h1 : (1 - L.q) * L.d1 < 1) (R : ℝ) (H : ∀ i j, lowerBounds L ((1 - L.q) * L.d1) R i < upperBounds L ((1 - L.q) * L.d1) R j) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨α0, y1, y6, E0, y40, y41⟩ := level_values M.numbers_pos h13 h31 d2 h1
  obtain ⟨H₀, lo, up⟩ := exists_between_bounds H
  generalize (1 - L.q) * L.d1 = α at *
  have x5 : shX L α 5 = 1 := rfl
  have x3 : shX L α 3 = 1 := rfl
  have x2 : shX L α 2 = 0 := rfl
  have v5 : shY L α 5 = 0 := rfl
  have v3 : shY L α 3 = 1 := rfl
  have v2 : shY L α 2 = 0 := rfl
  have l0 := lo 0
  have l1 := lo 1
  have l2 := lo 2
  have l3 := lo 3
  have u0 := up 0
  have u1 := up 1
  have u2 := up 2
  have u3 := up 3
  have u4 := up 4
  have u5 := up 5
  simp only [lowerBounds, upperBounds, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at l0 l1 l2 l3 u0 u1 u2 u3 u4 u5
  have y4' := sub_pos.2 y41
  refine isLocallyRupert_of_shearOpens M (H₀ := H₀) (ω := shE L α * R) α0 h1 (by linarith) (by linarith) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold Inward <;> rw [shU_eq, shV_eq]
  · rw [x5, x3, v5, v3]; linarith
  · rw [x5, x3, v5, v3]; linarith
  · rw [x3, v3, y6]; linear_combination mul_pos E0 (sub_pos.2 l2)
  · rw [x3, v3, y6]; linear_combination mul_pos E0 (sub_pos.2 l3)
  · rw [y1, y6]; linear_combination mul_pos E0 (sub_pos.2 u0)
  · rw [y1, y6]; linear_combination mul_pos E0 (sub_pos.2 u1)
  · rw [y1]; refine (mul_pos y4' (sub_pos.2 u2)).trans_eq ?_
    have := y4'.ne'
    field_simp; ring
  · rw [y1]; refine (mul_pos y4' (sub_pos.2 u3)).trans_eq ?_
    have := y4'.ne'
    field_simp; ring
  · rw [x2, v2]; refine (mul_pos y40 (sub_pos.2 u4)).trans_eq ?_
    have := y40.ne'
    field_simp; ring
  · rw [x2, v2]; refine (mul_pos y40 (sub_pos.2 u5)).trans_eq ?_
    have := y40.ne'
    field_simp; ring

/-! ### A quadrilateral with the hub -/

/-- **The quadrilateral `0 2 3 6`.** Look along `a (x 1 - x 0) + b (x 2 - x 0) - (x 3 - x 0)`. The first seven conditions give the outline, and the last three say that the heights of
`0`, `6`, `3`, `2` increase in this order. -/
theorem isLocallyRupert_of_quadrilateral0236 (M : Model x L) {a b : ℝ} (b0 : 0 < b) (c1 : 1 < a + b) (c2 : L.d1 < L.b13 * a) (c3 : L.d3 * a < L.b31)
    (c4 : L.b23 * b < L.d2) (c5 : L.d1 * (a + b - 1) < a) (c6 : b < L.d2 * (a + b - 1)) :
    let h := L.h a b (-1)
    0 < h 6 → h 6 < h 3 → h 3 < h 2 → IsLocallyRupert (univ.image x) := by
  intro h h1 h2 h3
  have a0 : 0 < a := by
    have P := M.numbers_pos
    exact (mul_pos P.d1 (by linarith)).trans c5
  obtain ⟨d, β, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, -⟩ := numbers F.T.rot M.k3
  rw [a1] at c2 c5; rw [a3] at c2; rw [a7, a8] at c3; rw [a6, a4] at c4; rw [a4] at c6
  have ip : ∀ m : ℝ³, ⟪m, U x a b (-1)⟫ = a * ⟪m, x 1 - x 0⟫ + b * ⟪m, x 2 - x 0⟫ - ⟪m, x 3 - x 0⟫ := fun m => by
    rw [U, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have ue : ⟪e, U x a b (-1)⟫ = a := by rw [ip, F.e1, F.e2, F.e3]; ring
  have uf : ⟪f, U x a b (-1)⟫ = b := by rw [ip, F.f1, F.f2, F.f3]; ring
  have ug : ⟪g, U x a b (-1)⟫ = -1 := by rw [ip, F.g1, F.g2, F.g3]; ring
  have O := ViewAlongAHubEdge.outline_6320 (u := U x a b (-1)) M.solid F (by rw [ue, uf, ug]; linarith) (by rw [uf, ug]; linarith)
    (by rw [ue, uf, ug]; linarith) (by rw [ue, ug]; linarith)
    (by rw [ue, uf]; exact add_pos (mul_pos F.T.cj.d0 a0) (mul_pos F.T.cj.b0 b0)) (by rw [ue, uf, ug]; linarith) (by rw [ue, ug]; linarith)
  have lt : ∀ i j, h i < h j → ⟪x i, U x a b (-1)⟫ < ⟪x j, U x a b (-1)⟫ := fun i j k => by
    rw [real_inner_comm, real_inner_comm (U x a b (-1)) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  refine MinimalityExtra.LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) O 2 fun l l1 l2 => ?_
  fin_cases l
  exacts [Or.inr (lt 6 3 h2), Or.inr (lt 3 2 h3), absurd rfl l1, absurd rfl l2]

/-! ### Examples -/

section examples
open Minimality.LevelCornerViews (exSolid exSolid_solid exSolid_caps)

/-- The solid `exSolid` with given inner products of its edges at the hub. -/
theorem exSolid_model {l m w E F G : ℝ³} {g₁₁ g₂₂ g₃₃ g₁₂ g₁₃ g₂₃ : ℝ}
    (h : (⟪E, l⟫ = 1 ∧ ⟪E, m⟫ = 0 ∧ ⟪E, w⟫ = 0) ∧ (⟪F, l⟫ = 0 ∧ ⟪F, m⟫ = 1 ∧ ⟪F, w⟫ = 0) ∧ ⟪G, l⟫ = 0 ∧ ⟪G, m⟫ = 0 ∧ ⟪G, w⟫ = 1)
    (g : g₁₁ = ⟪l, l⟫ ∧ g₂₂ = ⟪m, m⟫ ∧ g₃₃ = ⟪w, w⟫ ∧ g₁₂ = ⟪l, m⟫ ∧ g₁₃ = ⟪l, w⟫ ∧ g₂₃ = ⟪m, w⟫) :
    Model (exSolid l m w) ⟨1, 9 / 10, 3 / 5, 1, 5 / 4, 1 / 2, 1, 10 / 3, 5, g₁₁, g₂₂, g₃₃, g₁₂, g₁₃, g₂₃⟩ := by
  obtain ⟨⟨El, Em, Ew⟩, ⟨Fl, Fm, Fw⟩, Gl, Gm, Gw⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  have hS := exSolid_solid El Em Ew Fl Fm Fw Gl Gm Gw
  obtain ⟨c1, c2, c3⟩ := exSolid_caps l m w
  have z : exSolid l m w 0 = 0 := rfl
  refine ⟨hS.injective, hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert c1 using 1 <;> norm_num
  · convert c2 using 1 <;> norm_num
  · convert c3 using 1 <;> norm_num
  all_goals rw [z, sub_zero]; try rw [sub_zero]
  exacts [g1, g2, g3, g4, g5, g6]

/-- The numbers of the first example. -/
noncomputable def exLetters : Letters := ⟨1, 9 / 10, 3 / 5, 1, 5 / 4, 1 / 2, 1, 10 / 3, 5, 4, 13, 10, 6, -6, -9⟩

theorem exLetters_values : (exLetters.lam = 3 / 2 ∧ exLetters.mu = 7 / 5 ∧ exLetters.om = 5 / 2) ∧ (exLetters.p = 9 / 10 ∧ exLetters.q = 3 / 5) ∧
    (exLetters.s = 4 / 5 ∧ exLetters.r = 1 / 2 ∧ exLetters.t = 3 / 10) ∧ exLetters.dlt = 1 ∧ exLetters.gee = 4 / 5 ∧ exLetters.tau = 3 / 10 := by
  norm_num [exLetters, Letters.lam, Letters.mu, Letters.om, Letters.p, Letters.q, Letters.s, Letters.r, Letters.t, Letters.dlt, Letters.gee, Letters.tau,
    Letters.D1, Letters.D2, Letters.D3]

theorem exLetters_screen : shX exLetters (2 / 5) = ![2 / 5, -1 / 2, 0, 1, -34 / 125, 1, 11 / 70] ∧ shY exLetters (2 / 5) = ![2 / 5, 1, 0, 1, 41 / 125, 0, 43 / 35] ∧
    shZ exLetters = ![1, 1, 0, 0, 13 / 25, 0, 9 / 7] ∧ exLetters.h 0 (1 - 2 / 5) (2 / 5) = ![0, 6 / 5, 21 / 5, -7 / 5, 396 / 125, 29 / 25, -68 / 35] := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, ⟨a6, a7, a8⟩, a9, a10, a11⟩ := exLetters_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shX; rw [a1, a2, a3, a5, a6, a7, a8, a9, a10, a11]; ext i; fin_cases i <;> norm_num
  · unfold shY; rw [a2, a3, a5, a6, a7, a8, a9, a10, a11]; ext i; fin_cases i <;> norm_num
  · unfold shZ; rw [a2, a3, a9, a10, a11]; ext i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num [exLetters, Letters.h, Letters.D1, Letters.D2, Letters.D3]

theorem exLetters_products : (exLetters.dot (shx exLetters) (shx exLetters) = 3316 / 225 ∧ exLetters.dot (shx exLetters) (shz (2 / 5)) = -76 / 25 ∧
    exLetters.dot (shz (2 / 5)) (shz (2 / 5)) = 49 / 25) ∧ exLetters.dot (shx exLetters) (shy exLetters) = 2174 / 225 ∧
    exLetters.dot (shy exLetters) (shz (2 / 5)) = -64 / 25 ∧ exLetters.dot (shy exLetters) (shy exLetters) = 1561 / 225 := by
  obtain ⟨⟨a1, -, -⟩, ⟨a4, a5⟩, -⟩ := exLetters_values
  unfold shx shy shz
  rw [a1, a4, a5]
  norm_num [Letters.dot, exLetters]

theorem exLetters_rates : shT exLetters (2 / 5) = ![1419 / 2210, 333 / 442, 0, 41 / 221, 19677 / 55250, 0, 14821 / 15470] ∧
    shN exLetters (2 / 5) = ![1293 / 1105, 315 / 221, 0, 94 / 221, 18219 / 27625, 0, 13987 / 7735] := by
  obtain ⟨-, b1, b2, -⟩ := exLetters_screen
  obtain ⟨⟨c1, c2, c3⟩, c4, c5, c6⟩ := exLetters_products
  constructor
  · ext i; simp only [shT, b1, b2, c1, c2, c3, c4, c5, c6]; fin_cases i <;> norm_num
  · ext i; simp only [shN, b1, b2, c1, c2, c3, c4, c5]; fin_cases i <;> norm_num

/-- The scalar test, and so the ten inequalities, can be satisfied. Here `α = 2 / 5`, `R = 175 / 64`, and a level is `H₀ = 13 / 10`. -/
theorem exLetters_test (i : Fin 4) (j : Fin 6) : lowerBounds exLetters (2 / 5) (175 / 64) i < upperBounds exLetters (2 / 5) (175 / 64) j := by
  obtain ⟨⟨-, a2, -⟩, -, ⟨a6, -, -⟩, -, a10, -⟩ := exLetters_values
  obtain ⟨b0, b1, -, b3⟩ := exLetters_screen
  obtain ⟨t, n⟩ := exLetters_rates
  have e : shE exLetters (2 / 5) = 8 / 35 := by rw [shE, a2, a6, a10]; norm_num
  have lo : ∀ i, lowerBounds exLetters (2 / 5) (175 / 64) i < 13 / 10 := by
    intro i; simp only [lowerBounds, b0, b3, t, n, e]; fin_cases i <;> norm_num
  have up : ∀ j, 13 / 10 < upperBounds exLetters (2 / 5) (175 / 64) j := by
    intro j; simp only [upperBounds, b0, b1, b3, t, n, e]; fin_cases j <;> norm_num
  exact (lo i).trans (up j)

example : IsLocallyRupert (univ.image (exSolid !₂[2, 0, 0] !₂[3, 2, 0] !₂[-3, 0, 1])) := by
  have M : Model _ exLetters := exSolid_model (l := !₂[2, 0, 0]) (m := !₂[3, 2, 0]) (w := !₂[-3, 0, 1]) (E := !₂[1 / 2, -3 / 4, 3 / 2]) (F := !₂[0, 1 / 2, 0])
    (G := !₂[0, 0, 1]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq])
  have e : (1 - exLetters.q) * exLetters.d1 = 2 / 5 := by rw [exLetters_values.2.1.2]; norm_num [exLetters]
  refine isLocallyRupert_of_scalar_test M ?_ ?_ ?_ ?_ (by rw [e]; norm_num) (175 / 64) (by rw [e]; exact exLetters_test) <;> norm_num [exLetters]

/-- The conditions for the quadrilateral can be satisfied. -/
example : IsLocallyRupert (univ.image (exSolid !₂[2, 0, 0] !₂[0, 3, 0] !₂[3, 2, 1])) := by
  have M := exSolid_model (l := !₂[2, 0, 0]) (m := !₂[0, 3, 0]) (w := !₂[3, 2, 1]) (E := !₂[1 / 2, 0, -3 / 2]) (F := !₂[0, 1 / 3, -2 / 3]) (G := !₂[0, 0, 1])
    (g₁₁ := 4) (g₂₂ := 9) (g₃₃ := 14) (g₁₂ := 0) (g₁₃ := 6) (g₂₃ := 6)
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_three]) (by norm_num [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq])
  refine isLocallyRupert_of_quadrilateral0236 M (a := 17 / 10) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ <;> norm_num [Letters.h, Letters.D2]

end examples

end Minimality.TricappedRows
