module

public import MinimalityExtra.SectionShadow

/-!
# A wide upright rectangle in a slab

A solid lies between two parallel planes. It contains a rectangle that is perpendicular to the planes and reaches from one plane to the other. If the rectangle is wider than the solid in
some direction parallel to the planes, and the solid also has points in the two planes with different distances from the plane of the rectangle, then the solid is Rupert.

- `isRupert_of_boxes`: One shadow in a rectangle, and another one that reaches beyond the corners of a larger rectangle. The two centers are independent.
- `isRupert_of_six`: The main step. The solid has points near the four corners of the rectangle and near the two other points.
- `isRupert_of_rectangle`: The exact version, without conditions on the positions of the two points along the rectangle.
- `isRupert_of_near`: The version with room.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise
open Minimality

namespace MinimalityExtra.UprightRectangle

open SectionShadow

/-! ## Two rectangles -/

/-- One shadow is in a rectangle with the half sides `a`, `b` and the center `(c₀, c₁)`. Another one reaches beyond each corner of a larger rectangle with the center `(d₀, d₁)`. -/
theorem isRupert_of_boxes {V : Finset ℝ³} {e f : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    {a b A B c₀ c₁ d₀ d₁ : ℝ} (hA : a < A) (hB : b < B) (hin : ∀ x ∈ V, |⟪e 0, x⟫ - c₀| ≤ a ∧ |⟪e 1, x⟫ - c₁| ≤ b)
    (hout : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∃ y ∈ convexHull ℝ (V : Set ℝ³),
      A ≤ σ * (⟪f 0, y⟫ - d₀) ∧ B ≤ τ * (⟪f 1, y⟫ - d₁)) : IsRupert V := by
  refine isRupert_of_screens he hf !₂[d₀ - c₀, d₁ - c₁] fun x hx => ?_
  have hK : IsCompact (convexHull ℝ (V : Set ℝ³)) := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcl : IsClosed (screen f '' convexHull ℝ (V : Set ℝ³)) :=
    (hK.image (screen f).continuous_of_finiteDimensional).isClosed
  have hcv : Convex ℝ (screen f '' convexHull ℝ (V : Set ℝ³)) := (convex_convexHull ℝ _).linear_image _
  let U : Set ℝ² := {p | |p 0 - d₀| < A ∧ |p 1 - d₁| < B}
  have hU : IsOpen U := by
    have k0 : Continuous fun p : ℝ² => |p 0 - d₀| := by fun_prop
    have k1 : Continuous fun p : ℝ² => |p 1 - d₁| := by fun_prop
    exact (isOpen_lt k0 continuous_const).inter (isOpen_lt k1 continuous_const)
  refine interior_maximal (s := screen f '' convexHull ℝ (V : Set ℝ³)) (t := U) ?_ hU ?_
  · rintro p ⟨p0, p1⟩
    let S : Set ℝ² := (fun q => q + !₂[d₀, d₁]) ⁻¹' (screen f '' convexHull ℝ (V : Set ℝ³))
    have hSc : Convex ℝ S := hcv.translate_preimage_left _
    have hScl : IsClosed S := hcl.preimage (by fun_prop)
    have := mem_of_corners (S := S) (A := A) (B := B) (p := p - !₂[d₀, d₁]) hSc hScl ?_ ?_ ?_
    · simpa [S] using this
    · intro σ τ hσ hτ
      obtain ⟨y, hy, y0, y1⟩ := hout σ τ hσ hτ
      refine ⟨screen f y - !₂[d₀, d₁], ⟨y, hy, by simp⟩, ?_, ?_⟩
      · simpa [screen_apply] using y0
      · simpa [screen_apply] using y1
    · simpa using p0.le
    · simpa using p1.le
  · obtain ⟨h0, h1⟩ := hin x hx
    constructor
    · simp only [PiLp.add_apply, screen_apply]
      rw [show (!₂[d₀ - c₀, d₁ - c₁] : ℝ²) 0 + ⟪e 0, x⟫ - d₀ = ⟪e 0, x⟫ - c₀ by simp; ring]; linarith
    · simp only [PiLp.add_apply, screen_apply]
      rw [show (!₂[d₀ - c₀, d₁ - c₁] : ℝ²) 1 + ⟪e 1, x⟫ - d₁ = ⟪e 1, x⟫ - c₁ by simp; ring]; linarith

/-! ## Points nearby -/

/-- A unit vector has nearly the same product with two points nearby. -/
theorem inner_near {g y z : ℝ³} {r : ℝ} (hg : ‖g‖ = 1) (h : dist y z ≤ r) : ⟪g, z⟫ - r ≤ ⟪g, y⟫ ∧ ⟪g, y⟫ ≤ ⟪g, z⟫ + r := by
  have h1 : |⟪g, y - z⟫| ≤ r := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hg, one_mul, ← dist_eq_norm]
  rw [inner_sub_right] at h1
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  constructor <;> linarith

/-- The points at distance at most `r` from a convex set form a convex set. -/
theorem convex_near {S : Set ℝ³} (hS : Convex ℝ S) (r : ℝ) : Convex ℝ {x | ∃ y ∈ S, dist y x ≤ r} := by
  have : {x | ∃ y ∈ S, dist y x ≤ r} = S + Metric.closedBall 0 r := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_add, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, x - y, by rwa [← dist_eq_norm, dist_comm], by abel⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, hy, by simpa [dist_eq_norm] using hz⟩
  rw [this]
  exact hS.add (convex_closedBall _ _)

/-- If each vertex of a solid has a point of another one nearby, then each point has one. -/
theorem near_hull {V W : Finset ℝ³} {r : ℝ} (h : ∀ x ∈ V, ∃ y ∈ W, dist y x ≤ r) {x : ℝ³} (hx : x ∈ convexHull ℝ (V : Set ℝ³)) :
    ∃ y ∈ convexHull ℝ (W : Set ℝ³), dist y x ≤ r :=
  convexHull_min (fun x hx => by obtain ⟨y, hy, h⟩ := h x hx; exact ⟨y, subset_convexHull ℝ _ hy, h⟩) (convex_near (convex_convexHull ℝ _) r) hx

/-! ## The main step -/

section
variable {u : Fin 3 → ℝ³}

theorem inner_u (hu : Orthonormal ℝ u) (i j : Fin 3) : ⟪u i, u j⟫ = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.mp hu i j

/-- The axes of the second screen. The second axis is inclined with the slope `b`. -/
noncomputable def tilted (u : Fin 3 → ℝ³) (b : ℝ) : Fin 2 → ℝ³ := ![u 0, (√(1 + b ^ 2))⁻¹ • (b • u 1 + u 2)]

theorem root_pos (b : ℝ) : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem root_sq (b : ℝ) : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_root (b : ℝ) : 1 ≤ √(1 + b ^ 2) := by
  have := root_sq b; nlinarith [root_pos b, sq_nonneg b]

theorem orthonormal_tilted (hu : Orthonormal ℝ u) (b : ℝ) : Orthonormal ℝ (tilted u b) := by
  have h1 := root_sq b
  have h2 := (root_pos b).ne'
  have k : ⟪b • u 1 + u 2, b • u 1 + u 2⟫ = 1 + b ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_u hu]; simp; ring
  have k0 : ⟪u 0, b • u 1 + u 2⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, inner_u hu]; simp
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [tilted, hu.1]
  · change ⟪u 0, (√(1 + b ^ 2))⁻¹ • (b • u 1 + u 2)⟫ = 0
    rw [real_inner_smul_right, k0, mul_zero]
  · change ⟪(√(1 + b ^ 2))⁻¹ • (b • u 1 + u 2), u 0⟫ = 0
    rw [real_inner_smul_left, real_inner_comm, k0, mul_zero]
  · simp only [tilted, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right, k, ite_true]
    field_simp; linarith

theorem orthonormal_pair {n v : ℝ³} (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (h : ⟪n, v⟫ = 0) : Orthonormal ℝ ![n, v] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hn, hv, h, real_inner_comm]

/-- The values of the two axes of the tilted screen at a point near `p + x u 0 + y u 1 + z u 2`. -/
theorem tilted_near (hu : Orthonormal ℝ u) {b r x y z : ℝ} {p q : ℝ³} (h : dist q (p + (x • u 0 + y • u 1 + z • u 2)) ≤ r) :
    (⟪tilted u b 0, p⟫ + x - r ≤ ⟪tilted u b 0, q⟫ ∧ ⟪tilted u b 0, q⟫ ≤ ⟪tilted u b 0, p⟫ + x + r) ∧
    ⟪tilted u b 1, p⟫ + (b * y + z) / √(1 + b ^ 2) - r ≤ ⟪tilted u b 1, q⟫ ∧ ⟪tilted u b 1, q⟫ ≤ ⟪tilted u b 1, p⟫ + (b * y + z) / √(1 + b ^ 2) + r := by
  have h0 := inner_near ((orthonormal_tilted hu b).1 0) h
  have h1 := inner_near ((orthonormal_tilted hu b).1 1) h
  have e0 : ⟪tilted u b 0, p + (x • u 0 + y • u 1 + z • u 2)⟫ = ⟪tilted u b 0, p⟫ + x := by
    rw [inner_add_right]; congr 1
    simp only [tilted, Matrix.cons_val_zero, inner_add_right, real_inner_smul_right, inner_u hu]; simp
  have e1 : ⟪tilted u b 1, p + (x • u 0 + y • u 1 + z • u 2)⟫ = ⟪tilted u b 1, p⟫ + (b * y + z) / √(1 + b ^ 2) := by
    rw [inner_add_right]; congr 1
    simp only [tilted, Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_u hu]
    simp; ring
  rw [e0] at h0; rw [e1] at h1
  exact ⟨h0, h1⟩

/-- A point on the segment between two corners, one near `p + x u 0 + z u 2`, and one near `p + x' u 0 + y u 1 + z u 2`. -/
theorem combine {S : Set ℝ³} (hS : Convex ℝ S) {p : ℝ³} {x x' y z l r : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hP : ∃ q ∈ S, dist q (p + (x • u 0 + z • u 2)) ≤ r) (hQ : ∃ q ∈ S, dist q (p + (x' • u 0 + y • u 1 + z • u 2)) ≤ r) :
    ∃ q ∈ S, dist q (p + ((x + l * (x' - x)) • u 0 + (l * y) • u 1 + z • u 2)) ≤ r := by
  have := convex_near hS r hP hQ (sub_nonneg.2 h1) h0 (by ring)
  rwa [show (1 - l) • (p + (x • u 0 + z • u 2)) + l • (p + (x' • u 0 + y • u 1 + z • u 2)) = p + ((x + l * (x' - x)) • u 0 + (l * y) • u 1 + z • u 2) by module] at this

/-- **The main step.** The number `l` tells how far the four points of the second shadow are from the corners, on the way to the two other points. -/
theorem isRupert_of_six {V : Finset ℝ³} (hu : Orthonormal ℝ u) {n : ℝ³} (hn : ‖n‖ = 1) (hn2 : ⟪n, u 2⟫ = 0) {p : ℝ³}
    {D h c w x₀ x₁ y₀ y₁ b l ρ r : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hx₀ : l * x₀ ≤ ρ) (hx₁ : l * x₁ ≤ ρ) (hx₀' : l * (D - x₀) ≤ ρ) (hx₁' : l * (D - x₁) ≤ ρ)
    (hz : ∀ x ∈ V, -r ≤ ⟪u 2, x - p⟫ ∧ ⟪u 2, x - p⟫ ≤ h + r) (hw : ∀ x ∈ V, c - r ≤ ⟪n, x⟫ ∧ ⟪n, x⟫ ≤ c + w + r)
    (h00 : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + ((0 : ℝ) • u 0 + (0 : ℝ) • u 2)) ≤ r)
    (h10 : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + (D • u 0 + (0 : ℝ) • u 2)) ≤ r)
    (h01 : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + ((0 : ℝ) • u 0 + h • u 2)) ≤ r)
    (h11 : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + (D • u 0 + h • u 2)) ≤ r)
    (hb : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + (x₁ • u 0 + y₁ • u 1 + (0 : ℝ) • u 2)) ≤ r)
    (ht : ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist q (p + (x₀ • u 0 + y₀ • u 1 + h • u 2)) ≤ r)
    (hwide : w + 4 * r < D - 2 * ρ) (hhigh : √(1 + b ^ 2) * (h + 4 * r) < h + l * (b * (y₀ - y₁))) : IsRupert V := by
  have hs := root_pos b
  have hK := convex_convexHull ℝ (V : Set ℝ³)
  set s := √(1 + b ^ 2) with hsdef
  have hhigh' : h + 4 * r < h / s + l * (b * (y₀ - y₁)) / s := by
    rw [← add_div, lt_div_iff₀ hs]; linarith
  refine isRupert_of_boxes (orthonormal_pair hn (hu.1 2) hn2) (orthonormal_tilted hu b) (a := w / 2 + r) (b := h / 2 + r) (A := D / 2 - ρ - r)
    (B := (h / s + l * (b * (y₀ - y₁)) / s) / 2 - r) (c₀ := c + w / 2) (c₁ := ⟪u 2, p⟫ + h / 2)
    (d₀ := ⟪tilted u b 0, p⟫ + D / 2) (d₁ := ⟪tilted u b 1, p⟫ + (h / s + l * (b * (y₀ + y₁)) / s) / 2) (by linarith) (by linarith) ?_ ?_
  · intro x hx
    have k1 := hz x hx
    have k2 := hw x hx
    rw [inner_sub_right] at k1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · have e0 : (b * (l * y₁) + 0) / s = l * (b * (y₀ + y₁)) / s / 2 - l * (b * (y₀ - y₁)) / s / 2 := by ring
    have e1 : (b * (l * y₀) + h) / s = h / s + l * (b * (y₀ + y₁)) / s / 2 + l * (b * (y₀ - y₁)) / s / 2 := by ring
    intro σ τ hσ hτ
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · obtain ⟨q, hq, hd⟩ := combine hK h0 h1 h11 ht
      have := tilted_near (b := b) hu hd
      rw [← hsdef, e1] at this
      exact ⟨q, hq, by linarith only [hx₀', this], by linarith only [this]⟩
    · obtain ⟨q, hq, hd⟩ := combine hK h0 h1 h10 hb
      have := tilted_near (b := b) hu hd
      rw [← hsdef, e0] at this
      exact ⟨q, hq, by linarith only [hx₁', this], by linarith⟩
    · obtain ⟨q, hq, hd⟩ := combine hK h0 h1 h01 ht
      have := tilted_near (b := b) hu hd
      rw [← hsdef, e1] at this
      exact ⟨q, hq, by linarith, by linarith⟩
    · obtain ⟨q, hq, hd⟩ := combine hK h0 h1 h00 hb
      have := tilted_near (b := b) hu hd
      rw [← hsdef, e0] at this
      exact ⟨q, hq, by linarith, by linarith⟩

/-! ## The exact version -/

/-- A small slope makes the second shadow higher: The gain is linear in the slope, and the loss is quadratic. -/
theorem exists_slope {h κ : ℝ} (hh : 0 ≤ h) (hκ : κ ≠ 0) : ∃ b : ℝ, √(1 + b ^ 2) * h < h + b * κ := by
  have h1 : 0 < h + 1 := by linarith
  refine ⟨κ / (h + 1), ?_⟩
  have h2 : √(1 + (κ / (h + 1)) ^ 2) ≤ 1 + (κ / (h + 1)) ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [sq_nonneg ((κ / (h + 1)) ^ 2)]
  have h3 : κ / (h + 1) * κ = (κ / (h + 1)) ^ 2 * (h + 1) := by field_simp
  have h4 : 0 < (κ / (h + 1)) ^ 2 := by positivity
  rw [h3]
  linarith only [h4, mul_le_mul_of_nonneg_right h2 hh, mul_nonneg h4.le hh]

/-- **A wide upright rectangle in a slab.** -/
theorem isRupert_of_rectangle {V : Finset ℝ³} (hu : Orthonormal ℝ u) {n : ℝ³} (hn : ‖n‖ = 1) (hn2 : ⟪n, u 2⟫ = 0) {p : ℝ³} {D h x₀ x₁ y₀ y₁ : ℝ}
    (hz : ∀ x ∈ V, 0 ≤ ⟪u 2, x - p⟫ ∧ ⟪u 2, x - p⟫ ≤ h) (hw : ∀ x ∈ V, ∀ y ∈ V, ⟪n, x - y⟫ < D)
    (h00 : p ∈ convexHull ℝ (V : Set ℝ³)) (h10 : p + D • u 0 ∈ convexHull ℝ (V : Set ℝ³))
    (h01 : p + h • u 2 ∈ convexHull ℝ (V : Set ℝ³)) (h11 : p + (D • u 0 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³))
    (hb : p + (x₁ • u 0 + y₁ • u 1) ∈ convexHull ℝ (V : Set ℝ³)) (ht : p + (x₀ • u 0 + y₀ • u 1 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³))
    (hy : y₀ ≠ y₁) : IsRupert V := by
  have hV : V.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨p, h00⟩
  obtain ⟨xm, hxm, hmin⟩ := V.exists_min_image (fun x => ⟪n, x⟫) hV
  obtain ⟨xM, hxM, hmax⟩ := V.exists_max_image (fun x => ⟪n, x⟫) hV
  have hD := hw xM hxM xm hxm
  have hD0 := hw xm hxm xm hxm
  rw [sub_self, inner_zero_right] at hD0
  have hh : 0 ≤ h := (hz xm hxm).1.trans (hz xm hxm).2
  set ρ := (D - ⟪n, xM - xm⟫) / 4 with hρ
  have hρ0 : 0 < ρ := by linarith
  set B := |x₀| + |x₁| + D with hB
  have hB0 : 0 < B := by positivity
  set l := ρ / (B + ρ) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hlB : l * B ≤ ρ := by
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith only [hD, hρ, hρ0]
  have key : ∀ x, x ≤ B → l * x ≤ ρ := fun x hx => (mul_le_mul_of_nonneg_left hx hl0.le).trans hlB
  obtain ⟨b, hb'⟩ := exists_slope hh (mul_ne_zero hl0.ne' (sub_ne_zero.2 hy))
  have a0 := le_abs_self x₀; have a1 := le_abs_self x₁; have a2 := neg_abs_le x₀; have a3 := neg_abs_le x₁
  have a4 := abs_nonneg x₀; have a5 := abs_nonneg x₁
  have ex : ∀ {q q' : ℝ³}, q ∈ convexHull ℝ (V : Set ℝ³) → q = q' → ∃ y ∈ convexHull ℝ (V : Set ℝ³), dist y q' ≤ 0 :=
    fun hq e => ⟨_, hq, by rw [e, dist_self]⟩
  refine isRupert_of_six hu hn hn2 (p := p) (D := D) (h := h) (c := ⟪n, xm⟫) (w := ⟪n, xM - xm⟫) (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁) (b := b) (l := l) (ρ := ρ)
    (r := 0) hl0.le hl1 (key _ (by linarith)) (key _ (by linarith)) (key _ (by linarith)) (key _ (by linarith)) (fun x hx => ?_) (fun x hx => ?_)
    (ex h00 (by module)) (ex h10 (by module)) (ex h01 (by module)) (ex h11 rfl) (ex hb (by module)) (ex ht rfl) (by linarith) (by linarith)
  · have := hz x hx; constructor <;> linarith
  · have h1 := hmin x hx
    have h2 := hmax x hx
    rw [inner_sub_right]
    constructor <;> linarith

/-! ## The version with room -/

/-- **A wide upright rectangle in a slab, with room.** -/
theorem isRupert_of_near {V W : Finset ℝ³} (hu : Orthonormal ℝ u) {n : ℝ³} (hn : ‖n‖ = 1) (hn2 : ⟪n, u 2⟫ = 0) {p : ℝ³} {D h w L x₀ x₁ y₀ y₁ b r : ℝ}
    (hz : ∀ x ∈ V, 0 ≤ ⟪u 2, x - p⟫ ∧ ⟪u 2, x - p⟫ ≤ h) (hw : ∀ x ∈ V, ∀ y ∈ V, ⟪n, x - y⟫ ≤ w)
    (h00 : p ∈ convexHull ℝ (V : Set ℝ³)) (h10 : p + D • u 0 ∈ convexHull ℝ (V : Set ℝ³))
    (h01 : p + h • u 2 ∈ convexHull ℝ (V : Set ℝ³)) (h11 : p + (D • u 0 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³))
    (hb : p + (x₁ • u 0 + y₁ • u 1) ∈ convexHull ℝ (V : Set ℝ³)) (ht : p + (x₀ • u 0 + y₀ • u 1 + h • u 2) ∈ convexHull ℝ (V : Set ℝ³))
    (hL₀ : x₀ ≤ L) (hL₀' : D - x₀ ≤ L) (hL₁ : x₁ ≤ L) (hL₁' : D - x₁ ≤ L) (hD : 0 ≤ D) (hb0 : 0 ≤ b) (hy : y₁ ≤ y₀)
    (hr : 2 * r * (2 * √(1 + b ^ 2) + b * (y₀ - y₁) / L) < (D - w) / 2 * (b * (y₀ - y₁) / L) - (√(1 + b ^ 2) - 1) * h)
    (hVW : ∀ x ∈ V, ∃ y ∈ W, dist y x ≤ r) (hWV : ∀ y ∈ W, ∃ x ∈ V, dist y x ≤ r) : IsRupert W := by
  have hV : V.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨p, h00⟩
  obtain ⟨xm, hxm, hmin⟩ := V.exists_min_image (fun x => ⟪n, x⟫) hV
  have hw0 := hw xm hxm xm hxm
  rw [sub_self, inner_zero_right] at hw0
  have hh : 0 ≤ h := (hz xm hxm).1.trans (hz xm hxm).2
  have hr0 : 0 ≤ r := by obtain ⟨y, -, h⟩ := hVW xm hxm; exact dist_nonneg.trans h
  have hs := one_le_root b
  set s := √(1 + b ^ 2) with hsdef
  set k := b * (y₀ - y₁) / L with hk
  have hg : 0 ≤ b * (y₀ - y₁) := mul_nonneg hb0 (sub_nonneg.2 hy)
  have q1 : 0 ≤ (s - 1) * h := mul_nonneg (by linarith) hh
  have q2 : 0 ≤ r * s := mul_nonneg hr0 (by linarith)
  have hprod : 4 * (r * s) + (s - 1) * h < ((D - w) / 2 - 2 * r) * k := by linarith
  have hL0 : 0 ≤ L := by linarith only [hL₀, hL₀', hD]
  have hL : 0 < L := by
    refine lt_of_le_of_ne hL0 fun h => ?_
    rw [hk, ← h, div_zero] at hprod; linarith
  have hk1 : 0 < k := by
    refine lt_of_le_of_ne (div_nonneg hg hL.le) fun h => ?_
    rw [← h] at hprod; linarith
  have ha : (4 * (r * s) + (s - 1) * h) / k < (D - w) / 2 - 2 * r := by rwa [div_lt_iff₀ hk1]
  obtain ⟨ρ, h1, h2⟩ := exists_between ha
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) h1
  rw [div_lt_iff₀ hk1] at h1
  have hl0 : 0 ≤ ρ / L := by positivity
  have key : ∀ x, x ≤ L → ρ / L * x ≤ ρ := fun x hx => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]; exact mul_le_mul_of_nonneg_left hx hρ0.le
  have e : ρ / L * (b * (y₀ - y₁)) = ρ * k := by rw [hk]; ring
  have ex : ∀ {q q' : ℝ³}, q ∈ convexHull ℝ (V : Set ℝ³) → q = q' → ∃ y ∈ convexHull ℝ (W : Set ℝ³), dist y q' ≤ r :=
    fun hq e => e ▸ near_hull hVW hq
  refine isRupert_of_six hu hn hn2 (p := p) (D := D) (h := h) (c := ⟪n, xm⟫) (w := w) (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁) (b := b) (l := ρ / L) (ρ := ρ)
    (r := r) hl0 ((div_le_one hL).2 (by linarith only [hL₀, hL₀', hw0, hr0, h2])) (key _ hL₀) (key _ hL₁) (key _ hL₀') (key _ hL₁')
      (fun x hx => ?_) (fun x hx => ?_)
    (ex h00 (by module)) (ex h10 (by module)) (ex h01 (by module)) (ex h11 rfl) (ex hb (by module)) (ex ht rfl) (by linarith only [h2])
      (by rw [e, ← hsdef]; linarith only [h1])
  · obtain ⟨y, hy, hd⟩ := hWV x hx
    have h1 := inner_near (hu.1 2) hd
    have h2 := hz y hy
    rw [inner_sub_right] at h2 ⊢
    constructor <;> linarith only [h1, h2]
  · obtain ⟨y, hy, hd⟩ := hWV x hx
    have h1 := inner_near hn hd
    have h2 := hmin y hy
    have h3 := hw y hy xm hxm
    rw [inner_sub_right] at h3
    constructor <;> linarith

end

end MinimalityExtra.UprightRectangle
