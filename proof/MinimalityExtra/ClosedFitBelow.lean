module

public import MinimalityExtra.ThreefoldEdge
public import MinimalityExtra.PassRupert
public import MinimalityExtra.CompactFamily
public import Minimality.BoxLemma

/-!
# Symmetric solids below a closed fit

`cap x z p` has the apex `0`, the vertices `p 0`, `p 1`, `p 2` (unit vectors, any two with the product `g`) and the vertices
`w k = z p k + x (p i + p j)`. This file proves that the solid is Rupert if a certain closed fit exists for it or for a solid with the same `x`, `g`
and a larger `z`.

The inner copy is seen along `p 1 - p 2`, the normal of a mirror. Its shadow is a pentagon: `p 1` and `p 2` have the same image, and so have `w 1` and
`w 2`. The outer copy is seen in a direction with two parameters `t`, `f`, and only four of its vertices are used, `p 0`, `p 1`, `p 2`, `w 1`. The
horizontal axis of the screen is the image of `p 1 - p 0`. The two images of `p 0` are placed at the origin, and the vertical coordinate is divided by
`√((1-g)(1+2g)/2)`. Then

* the inner points are `(0,0)`, `(1,0)`, `(1-g,1)`, `(1-x-g(x+z), x+z)`, `(1-z-2gx, 2x)`;
* the outer points are `(0,0)`, `(L,0)`, `(U,1/r)`, `(X,Y/r)`, where `r² = (1+2g)/3 + 3(1-g)t²/2` and `L² = 2(1-g)(1-f²)`.

The four functions `v`, `side1`, `side2`, `side3` are positive multiples of the distances from the sides of the outer quadrilateral.

* `isRupert_of_slacks`: if they are positive at the five inner points, after a common shift, then the solid is Rupert.
* `isRupert_of_fit`: the same if `(0,0)` lies at the corner, `(1,0)` on the lower side, and `(1-g,1)` possibly on the next side. An increase of `t`
  moves this side outward, and then a shift moves the inner points off the other two sides.
* `isRupert_below`: when `z` decreases, with the two poses fixed, all other inner points move into the quadrilateral.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace ClosedFitBelow

open Robust ArcCap ThreefoldNear ThreefoldEdge

/-- Lower bound for a product. -/
theorem mul_lo {a b A B : ℝ} (ha : A ≤ a) (hb : B ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) : A * B ≤ a * b := mul_le_mul ha hb hB (hA.trans ha)

/-- Upper bound for a product. -/
theorem mul_hi {a b A B : ℝ} (ha : a ≤ A) (hb : b ≤ B) (h0 : 0 ≤ b) (hA : 0 ≤ A) : a * b ≤ A * B := mul_le_mul ha hb h0 hA

theorem le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by nlinarith [sq_nonneg (a - b)]

/-! ## Two pairs of screen axes -/

theorem inner_sh_frame (e n : ℝ³) (m : ℝ²) (w : ℝ³) : ⟪m, sh (Minimality.frameMat e n) w⟫ = m 0 * ⟪e, w⟫ + m 1 * ⟪n, w⟫ := by
  rw [sh_eq, inner2, Robust.inner3, Robust.inner3]
  simp [Minimality.frameMat]

/-- **A passage from two pairs of orthogonal axes.** In each pair the first axis has the length 1 and the second one the length `k`. So the vertical
coordinates of both shadows are multiplied by `k`. -/
theorem isRupert_of_axes {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ℝ³] {w : ι → ℝ³} {E V E' V' : ℝ³} {k : ℝ} (hk : 0 < k)
    (h1 : ⟪E, E⟫ = 1) (h2 : ⟪V, V⟫ = k ^ 2) (h3 : ⟪E, V⟫ = 0) (h1' : ⟪E', E'⟫ = 1) (h2' : ⟪V', V'⟫ = k ^ 2) (h3' : ⟪E', V'⟫ = 0)
    (o₁ o₂ : ℝ) (h : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∀ i, ∃ j, a * (o₁ + ⟪E', w i⟫) + b * (o₂ + ⟪V', w i⟫) < a * ⟪E, w j⟫ + b * ⟪V, w j⟫) :
    IsRupert (Finset.univ.image w) := by
  have hn : ∀ {A : ℝ³}, ⟪A, A⟫ = k ^ 2 → ⟪k⁻¹ • A, k⁻¹ • A⟫ = 1 := fun {A} hA => by
    rw [real_inner_smul_left, real_inner_smul_right, hA]; field_simp
  have ho : ∀ {A B : ℝ³}, ⟪A, B⟫ = 0 → ⟪A, k⁻¹ • B⟫ = 0 := fun {A B} hA => by rw [real_inner_smul_right, hA, mul_zero]
  refine Pass.isRupert (o := !₂[o₁, k⁻¹ * o₂]) (Minimality.frameMat_mem_SO3 E' (k⁻¹ • V') h1' (hn h2') (ho h3'))
    (Minimality.frameMat_mem_SO3 E (k⁻¹ • V) h1 (hn h2) (ho h3)) fun m hm i => ?_
  have hm' : m 0 ≠ 0 ∨ m 1 * k⁻¹ ≠ 0 := by
    by_contra! hc
    refine hm ?_
    ext l
    fin_cases l
    · exact hc.1
    · exact (mul_eq_zero.1 hc.2).resolve_right (inv_ne_zero hk.ne')
  obtain ⟨j, hj⟩ := h _ _ hm' i
  refine ⟨j, ?_⟩
  rw [inner_add_right, inner_sh_frame, inner_sh_frame, inner2, real_inner_smul_left, real_inner_smul_left]
  have e0 : (!₂[o₁, k⁻¹ * o₂] : ℝ²) 0 = o₁ := rfl
  have e1 : (!₂[o₁, k⁻¹ * o₂] : ℝ²) 1 = k⁻¹ * o₂ := rfl
  rw [e0, e1]
  linarith

/-- A point that lies to the left of the four sides of a closed polygon is not beyond all its corners in any direction. -/
theorem exists_corner {a b x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h0 : 0 < x₀ * y₁ - y₀ * x₁) (h1 : 0 < x₁ * y₂ - y₁ * x₂)
    (h2 : 0 < x₂ * y₃ - y₂ * x₃) (h3 : 0 < x₃ * y₀ - y₃ * x₀) :
    0 < a * x₀ + b * y₀ ∨ 0 < a * x₁ + b * y₁ ∨ 0 < a * x₂ + b * y₂ ∨ 0 < a * x₃ + b * y₃ := by
  by_contra! hc
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  -- the coordinates of the four corners along the line
  have key : ∀ {x y x' y' : ℝ}, 0 < x * y' - y * x' → a * x + b * y ≤ 0 → a * x' + b * y' ≤ 0 →
      0 < (a * x + b * y) * (a * y' - b * x') - (a * y - b * x) * (a * x' + b * y') := fun {x y x' y'} h _ _ => by
    have : (a * x + b * y) * (a * y' - b * x') - (a * y - b * x) * (a * x' + b * y') = (a ^ 2 + b ^ 2) * (x * y' - y * x') := by ring
    rw [this]; exact mul_pos pos h
  have k0 := key h0 c0 c1
  have k1 := key h1 c1 c2
  have k2 := key h2 c2 c3
  have k3 := key h3 c3 c0
  generalize a * x₀ + b * y₀ = p₀ at *
  generalize a * x₁ + b * y₁ = p₁ at *
  generalize a * x₂ + b * y₂ = p₂ at *
  generalize a * x₃ + b * y₃ = p₃ at *
  generalize a * y₀ - b * x₀ = q₀ at *
  generalize a * y₁ - b * x₁ = q₁ at *
  generalize a * y₂ - b * x₂ = q₂ at *
  generalize a * y₃ - b * x₃ = q₃ at *
  clear key h0 h1 h2 h3
  -- a corner on the line gives a contradiction at its two neighbors
  have zero : ∀ {P Q p q p' q' : ℝ}, p ≤ 0 → p' ≤ 0 → P = 0 → 0 < p * Q - q * P → 0 < P * q' - Q * p' → False := by
    intro P Q p q p' q' hp hp' hP h h'
    subst hP
    rcases le_total 0 Q with hQ | hQ
    · linarith only [h, mul_nonneg hQ (neg_nonneg.2 hp)]
    · linarith only [h', mul_nonneg (neg_nonneg.2 hQ) (neg_nonneg.2 hp')]
  rcases c0.eq_or_lt with e0 | n0
  · exact zero c3 c1 e0 k3 k0
  rcases c1.eq_or_lt with e1 | n1
  · exact zero c0 c2 e1 k0 k1
  rcases c2.eq_or_lt with e2 | n2
  · exact zero c1 c3 e2 k1 k2
  rcases c3.eq_or_lt with e3 | n3
  · exact zero c2 c0 e3 k2 k3
  -- otherwise the slopes `q / p` decrease all the way round
  have slope : ∀ {p q p' q' : ℝ}, p < 0 → p' < 0 → 0 < p * q' - q * p' → q / p < q' / p' := fun {p q p' q'} hp hp' h => by
    rw [← sub_pos, div_sub_div _ _ hp'.ne hp.ne]
    exact div_pos (by linarith) (mul_pos_of_neg_of_neg hp' hp)
  exact lt_irrefl _ (((slope n0 n1 k0).trans (slope n1 n2 k1)).trans ((slope n2 n3 k2).trans (slope n3 n0 k3)))

/-! ## The outer quadrilateral -/

/-- `√((1+2g)/3 + 3(1-g)t²/2)`. -/
noncomputable def rad (g t : ℝ) : ℝ := √((1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2)

/-- The horizontal coordinate of `p 2`. -/
noncomputable def cU (g t f r L : ℝ) : ℝ := L / 2 + 3 * (1 - g) / 2 * t * f / r

/-- The horizontal coordinate of `w 1`. -/
noncomputable def cX (x z g t f r L : ℝ) : ℝ :=
  (1 + z - x) / 2 * L + ((1 + x - z) * (1 - g) / 2 * t - (2 * x + z - 1) * (1 + 2 * g) / 3) * f / r

/-- The vertical coordinate of `w 1`, times `r`. -/
noncomputable def cY (x z t : ℝ) : ℝ := (1 + x - z) / 3 + (2 * x + z - 1) * t

/-- The side from `(L,0)` to `(U,1/r)`. -/
def side1 (r L U u v : ℝ) : ℝ := L - u - r * (L - U) * v
/-- The side from `(U,1/r)` to `(X,Y/r)`. -/
def side2 (r U X Y u v : ℝ) : ℝ := U * Y - X + u * (1 - Y) - r * v * (U - X)
/-- The side from `(X,Y/r)` to `(0,0)`. -/
def side3 (r X Y u v : ℝ) : ℝ := Y * u - r * X * v

/-- The point `(u,v)` lies strictly inside the quadrilateral. -/
def Inside (r L U X Y u v : ℝ) : Prop := 0 < v ∧ 0 < side1 r L U u v ∧ 0 < side2 r U X Y u v ∧ 0 < side3 r X Y u v

theorem Inside.exists_corner {r L U X Y u v : ℝ} (hr : 0 < r) (hL : 0 < L) (h : Inside r L U X Y u v) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a * (0 - u) + b * (0 - v) ∨ 0 < a * (L - u) + b * (0 - v) ∨ 0 < a * (U - u) + b * (1 / r - v) ∨
      0 < a * (X - u) + b * (Y / r - v) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ClosedFitBelow.exists_corner hab ?_ ?_ ?_ ?_
  · have := mul_pos hL h0
    linarith
  · have e : (L - u) * (1 / r - v) - (0 - v) * (U - u) = side1 r L U u v / r := by unfold side1; field_simp; ring
    rw [e]; exact div_pos h1 hr
  · have e : (U - u) * (Y / r - v) - (1 / r - v) * (X - u) = side2 r U X Y u v / r := by unfold side2; field_simp; ring
    rw [e]; exact div_pos h2 hr
  · have e : (X - u) * (0 - v) - (Y / r - v) * (0 - u) = side3 r X Y u v / r := by unfold side3; field_simp; ring
    rw [e]; exact div_pos h3 hr

/-! ## The two pairs of axes -/

section Axes

variable {g t f r L : ℝ} {p : Fin 3 → ℝ³}

/-- Coordinates of the horizontal axis of the outer screen. -/
noncomputable def outE (g t f r L : ℝ) : Fin 3 → ℝ :=
  ![-(L / (2 * (1 - g))) + f / r * (-t / 2 - 1 / 3), L / (2 * (1 - g)) + f / r * (-t / 2 - 1 / 3), f / r * (t - 1 / 3)]

/-- Coordinates of the vertical axis of the outer screen. -/
noncomputable def outV (g t r : ℝ) : Fin 3 → ℝ :=
  ![(-1 / (3 * (1 - g)) + t / (1 + 2 * g)) / r, (-1 / (3 * (1 - g)) + t / (1 + 2 * g)) / r, (2 / (3 * (1 - g)) + t / (1 + 2 * g)) / r]

/-- Coordinates of the horizontal axis of the inner screen. -/
def inE : Fin 3 → ℝ := ![-1, 0, 0]

/-- Coordinates of the vertical axis of the inner screen. -/
noncomputable def inV (g : ℝ) : Fin 3 → ℝ :=
  ![-2 * g / ((1 - g) * (1 + 2 * g)), 1 / ((1 - g) * (1 + 2 * g)), 1 / ((1 - g) * (1 + 2 * g))]

/-- The product of two vectors with given coordinates. -/
theorem inner_mk (hp : Sym g p) (a b c a' b' c' : ℝ) : ⟪comb p ![a, b, c], comb p ![a', b', c']⟫ =
    a * a' + b * b' + c * c' + g * (a * (b' + c') + b * (a' + c') + c * (a' + b')) := by
  have h : ∀ i j, ⟪p i, p j⟫ = if i = j then 1 else g := hp
  simp only [comb, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h]
  simp
  ring

variable (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hr : 0 < r)
include hp hg

theorem outE_self (hr : 0 < r) (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2)) :
    ⟪comb p (outE g t f r L), comb p (outE g t f r L)⟫ = 1 := by
  have hb : 1 - g ≠ 0 := by linarith
  rw [outE, inner_mk hp]
  have e1 : L ^ 2 / (2 * (1 - g)) = 1 - f ^ 2 := by rw [hL]; field_simp
  have e2 : (f / r) ^ 2 * ((1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) = f ^ 2 := by rw [← hr2]; field_simp
  have e3 : L ^ 2 / (2 * (1 - g)) = 2 * (1 - g) * (L / (2 * (1 - g))) ^ 2 := by field_simp
  rw [e3] at e1
  linear_combination e1 + e2

include hg'

theorem outV_self (hr : 0 < r) (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) :
    ⟪comb p (outV g t r), comb p (outV g t r)⟫ = 2 / ((1 - g) * (1 + 2 * g)) := by
  have hb : 1 - g ≠ 0 := by linarith only [hg]
  rw [outV, inner_mk hp]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + 2 * g := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = 1 - g := ⟨_, rfl⟩
  rw [← hb'] at hr2 hb ⊢
  rw [← hq] at hr2 hg' ⊢
  have e : 2 / (b * q) = 2 / (b * q) * (q / 3 + 3 * b / 2 * t ^ 2) / r ^ 2 := by
    rw [← hr2]; field_simp
  rw [e]
  have hq0 := hg'.ne'
  have e1 : g = 1 - b := by linarith only [hb']
  have e2 : q = 3 - 2 * b := by linarith only [hq, hb']
  rw [e1]
  field_simp
  rw [e2]
  ring

theorem outE_outV (hr : 0 < r) : ⟪comb p (outE g t f r L), comb p (outV g t r)⟫ = 0 := by
  have hb : 1 - g ≠ 0 := by linarith
  have hq : 1 + 2 * g ≠ 0 := hg'.ne'
  rw [outE, outV, inner_mk hp]
  field_simp
  ring

theorem inV_self : ⟪comb p (inV g), comb p (inV g)⟫ = 2 / ((1 - g) * (1 + 2 * g)) := by
  have hb : 1 - g ≠ 0 := by linarith
  have hq : 1 + 2 * g ≠ 0 := hg'.ne'
  rw [inV, inner_mk hp]
  field_simp
  ring

theorem inE_inV : ⟪comb p inE, comb p (inV g)⟫ = 0 := by
  have hb : 1 - g ≠ 0 := by linarith
  have hq : 1 + 2 * g ≠ 0 := hg'.ne'
  rw [inE, inV, inner_mk hp]
  field_simp
  ring

omit hg hg' in
theorem inE_self : ⟪comb p inE, comb p inE⟫ = 1 := by
  rw [inE, inner_mk hp]; ring

omit hg hg' in
/-- The horizontal coordinates in the inner screen. -/
theorem inE_mk (a b c : ℝ) : ⟪comb p inE, comb p ![a, b, c]⟫ = -(a + g * (b + c)) := by
  rw [inE, inner_mk hp]; ring

/-- The vertical coordinates in the inner screen. -/
theorem inV_mk (a b c : ℝ) : ⟪comb p (inV g), comb p ![a, b, c]⟫ = b + c := by
  have hb : 1 - g ≠ 0 := by linarith
  have hq : 1 + 2 * g ≠ 0 := hg'.ne'
  rw [inV, inner_mk hp]
  field_simp
  ring

omit hg' in
/-- The horizontal coordinates in the outer screen, from the image of `p 0`. -/
theorem outE_mk (a b c : ℝ) : ⟪comb p (outE g t f r L), comb p ![a, b, c]⟫ - ⟪comb p (outE g t f r L), comb p ![1, 0, 0]⟫ =
    L / 2 * (b - a + 1) + f / r * ((1 - g) * t * (c - (a - 1 + b) / 2) - (1 + 2 * g) / 3 * (a - 1 + b + c)) := by
  have hb : 1 - g ≠ 0 := by linarith
  rw [outE, inner_mk hp, inner_mk hp]
  field_simp
  ring

/-- The vertical coordinates in the outer screen, from the image of `p 0`. -/
theorem outV_mk (a b c : ℝ) : ⟪comb p (outV g t r), comb p ![a, b, c]⟫ - ⟪comb p (outV g t r), comb p ![1, 0, 0]⟫ =
    (2 / 3 * (c - (a - 1 + b) / 2) + t * (a - 1 + b + c)) / r := by
  have hb : 1 - g ≠ 0 := by linarith
  have e1 : t / (1 + 2 * g) * (1 + 2 * g) = t := div_mul_cancel₀ _ hg'.ne'
  have e2 : 1 / (3 * (1 - g)) * (1 - g) = 1 / 3 := by field_simp
  have e3 : -1 / (3 * (1 - g)) = -(1 / (3 * (1 - g))) := neg_div _ _
  have e4 : 2 / (3 * (1 - g)) = 2 * (1 / (3 * (1 - g))) := by ring
  rw [outV, inner_mk hp, inner_mk hp, e3, e4]
  linear_combination (a - 1 + b + c) / r * e1 + (2 * c - (a - 1 + b)) / r * e2

end Axes

/-! ## Passages -/

/-- **The solid is Rupert if the five inner points, after a common shift, are strictly inside the quadrilateral.** -/
theorem isRupert_of_slacks [DecidableEq ℝ³] {x z g t f r L : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : 0 < L) (hL2 : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2)) (α β : ℝ)
    (h : ∀ q ∈ ({(0, 0), (1, 0), (1 - g, 1), (1 - x - g * (x + z), x + z), (1 - z - 2 * g * x, 2 * x)} : Set (ℝ × ℝ)),
      Inside r L (cU g t f r L) (cX x z g t f r L) (cY x z t) (q.1 + α) (q.2 + β)) :
    IsRupert (Finset.univ.image (cap x z p)) := by
  have hk : 0 < 2 / ((1 - g) * (1 + 2 * g)) := div_pos two_pos (mul_pos (by linarith only [hg]) hg')
  have hk2 := (Real.sq_sqrt hk.le).symm
  obtain ⟨e, he⟩ : ∃ e, e = ⟪comb p (outE g t f r L), comb p ![1, 0, 0]⟫ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ⟪comb p (outV g t r), comb p ![1, 0, 0]⟫ := ⟨_, rfl⟩
  refine isRupert_of_axes (E := comb p (outE g t f r L)) (V := comb p (outV g t r)) (E' := comb p inE) (V' := comb p (inV g))
    (Real.sqrt_pos.2 hk) (outE_self hp hg hr hr2 hL2) ((outV_self hp hg hg' hr hr2).trans hk2) (outE_outV hp hg hg' hr) (inE_self hp)
    ((inV_self hp hg hg').trans hk2) (inE_inV hp hg hg') (e + 1 + α) (n + β) fun a b hab => ?_
  -- the four outer corners
  have c0 : ⟪comb p (outE g t f r L), cap x z p 1⟫ = e + 0 ∧ ⟪comb p (outV g t r), cap x z p 1⟫ = n + 0 := by
    rw [cap_eq_comb, cv1, he, hn, add_zero, add_zero]; exact ⟨rfl, rfl⟩
  have c1 : ⟪comb p (outE g t f r L), cap x z p 2⟫ = e + L ∧ ⟪comb p (outV g t r), cap x z p 2⟫ = n + 0 := by
    rw [cap_eq_comb, cv2]
    have h1 := outE_mk (t := t) (f := f) (r := r) (L := L) hp hg 0 1 0
    have h2 := outV_mk (t := t) (r := r) hp hg hg' 0 1 0
    rw [← he] at h1; rw [← hn] at h2
    constructor
    · linear_combination h1
    · linear_combination h2
  have c2 : ⟪comb p (outE g t f r L), cap x z p 3⟫ = e + cU g t f r L ∧ ⟪comb p (outV g t r), cap x z p 3⟫ = n + 1 / r := by
    rw [cap_eq_comb, cv3]
    have h1 := outE_mk (t := t) (f := f) (r := r) (L := L) hp hg 0 0 1
    have h2 := outV_mk (t := t) (r := r) hp hg hg' 0 0 1
    rw [← he] at h1; rw [← hn] at h2
    constructor
    · unfold cU; linear_combination h1
    · linear_combination h2
  have c3 : ⟪comb p (outE g t f r L), cap x z p 5⟫ = e + cX x z g t f r L ∧ ⟪comb p (outV g t r), cap x z p 5⟫ = n + cY x z t / r := by
    rw [cap_eq_comb, cv5]
    have h1 := outE_mk (t := t) (f := f) (r := r) (L := L) hp hg x z x
    have h2 := outV_mk (t := t) (r := r) hp hg hg' x z x
    rw [← he] at h1; rw [← hn] at h2
    constructor
    · unfold cX; linear_combination h1
    · unfold cY; linear_combination h2
  have main : ∀ q ∈ ({(0, 0), (1, 0), (1 - g, 1), (1 - x - g * (x + z), x + z), (1 - z - 2 * g * x, 2 * x)} : Set (ℝ × ℝ)),
      ∃ j, a * (e + (q.1 + α)) + b * (n + (q.2 + β)) < a * ⟪comb p (outE g t f r L), cap x z p j⟫ + b * ⟪comb p (outV g t r), cap x z p j⟫ := by
    intro q hq
    rcases (h q hq).exists_corner hr hL hab with h | h | h | h
    · exact ⟨1, by rw [c0.1, c0.2]; linarith only [h]⟩
    · exact ⟨2, by rw [c1.1, c1.2]; linarith only [h]⟩
    · exact ⟨3, by rw [c2.1, c2.2]; linarith only [h]⟩
    · exact ⟨5, by rw [c3.1, c3.2]; linarith only [h]⟩
  -- the inner points
  have inner : ∀ (A B C : ℝ) (q : ℝ × ℝ), q ∈ ({(0, 0), (1, 0), (1 - g, 1), (1 - x - g * (x + z), x + z), (1 - z - 2 * g * x, 2 * x)} : Set (ℝ × ℝ)) →
      1 - (A + g * (B + C)) = q.1 → B + C = q.2 → ∃ j, a * (e + 1 + α + ⟪comb p inE, comb p ![A, B, C]⟫) +
        b * (n + β + ⟪comb p (inV g), comb p ![A, B, C]⟫) <
          a * ⟪comb p (outE g t f r L), cap x z p j⟫ + b * ⟪comb p (outV g t r), cap x z p j⟫ := by
    intro A B C q hq h1 h2
    obtain ⟨j, hj⟩ := main q hq
    refine ⟨j, lt_of_eq_of_lt ?_ hj⟩
    rw [inE_mk hp, inV_mk hp hg hg', ← h1, ← h2]
    ring
  intro i
  rw [cap_eq_comb x z p i]
  revert i
  apply forall_seven
  · exact inner _ _ _ (1, 0) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (0, 0) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (1 - g, 1) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (1 - g, 1) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (1 - z - 2 * g * x, 2 * x) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (1 - x - g * (x + z), x + z) (by simp) (by ring) (by ring)
  · exact inner _ _ _ (1 - x - g * (x + z), x + z) (by simp) (by ring) (by ring)

theorem rad_pos {g : ℝ} (hg : g < 1) (hg' : 0 < 1 + 2 * g) (t : ℝ) : 0 < rad g t :=
  Real.sqrt_pos.2 (by have : 0 < 1 - g := by linarith
                      positivity)

theorem rad_sq {g : ℝ} (hg : g < 1) (hg' : 0 < 1 + 2 * g) (t : ℝ) : rad g t ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2 :=
  Real.sq_sqrt (by have : 0 < 1 - g := by linarith
                   positivity)

/-- A small increase of `t` moves the side from `p 1` to `p 2` away from the point `(1-g,1)`. -/
theorem side1_increases {g t f r L t' r' : ℝ} (hg : g < 1) (hr : 0 < r) (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : 0 < L)
    (hr' : 0 < r') (hr2' : r' ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t' ^ 2) (htt : t < t') (h0 : 0 ≤ t + t')
    (h : L * (t + t') < 4 * r * f) (hB : 0 ≤ side1 r L (cU g t f r L) (1 - g) 1) : 0 < side1 r' L (cU g t' f r' L) (1 - g) 1 := by
  have e : ∀ {s ρ : ℝ}, 0 < ρ → side1 ρ L (cU g s f ρ L) (1 - g) 1 = L - (1 - g) - ρ * L / 2 + 3 * (1 - g) / 2 * s * f := fun {s ρ} hρ => by
    unfold side1 cU; field_simp; ring
  rw [e hr] at hB
  rw [e hr']
  have hb : 0 < 1 - g := by linarith only [hg]
  have h1 : r ≤ r' := by
    refine le_of_sq_le ?_ hr'.le
    rw [hr2, hr2']
    linarith only [mul_nonneg hb.le (mul_nonneg h0 (sub_nonneg.2 htt.le))]
  -- `(r' - r) · 2r ≤ r'² - r²`
  have h2 : (r' - r) * (2 * r) ≤ 3 * (1 - g) / 2 * ((t' - t) * (t + t')) := by
    linarith only [hr2, hr2', mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  have h3 : (r' - r) * (2 * r) * L < 3 * (1 - g) / 2 * (t' - t) * (4 * r * f) := by
    have := mul_le_mul_of_nonneg_right h2 hL.le
    have := mul_lt_mul_of_pos_left h (mul_pos (show 0 < 3 * (1 - g) / 2 by linarith only [hg]) (sub_pos.2 htt))
    linarith
  have h4 : (r' - r) * L < 3 * (1 - g) / 2 * (t' - t) * (2 * f) := by
    have : 2 * r * ((r' - r) * L) < 2 * r * (3 * (1 - g) / 2 * (t' - t) * (2 * f)) := by linarith only [h3]
    exact lt_of_mul_lt_mul_left this (by linarith only [hr])
  linarith only [hB, h4]

/-- **The solid is Rupert if the inner pentagon fits into the closed quadrilateral as follows.** The points `(0,0)` and `(1,0)` are on its boundary, and
`(1-g,1)` may be on the side `side1`. All other distances are positive. -/
theorem isRupert_of_fit [DecidableEq ℝ³] {x z g t f r L U X Y : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : 1 < L) (hL2 : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2))
    (hU : U = cU g t f r L) (hX : X = cX x z g t f r L) (hY : Y = cY x z t) (ht0 : 0 ≤ t) (ht : L * t < 2 * r * f)
    (hY0 : 0 < Y) (hY1 : Y < 1) (hUX : X < U * Y) (hs : 0 < x + z) (hx : 0 < x)
    (j1 : 0 ≤ side1 r L U (1 - g) 1) (j2 : 0 < side2 r U X Y (1 - g) 1) (j3 : 0 < side3 r X Y (1 - g) 1)
    (m1 : 0 < side1 r L U (1 - x - g * (x + z)) (x + z)) (m2 : 0 < side2 r U X Y (1 - x - g * (x + z)) (x + z))
    (m3 : 0 < side3 r X Y (1 - x - g * (x + z)) (x + z))
    (n1 : 0 < side1 r L U (1 - z - 2 * g * x) (2 * x)) (n2 : 0 < side2 r U X Y (1 - z - 2 * g * x) (2 * x))
    (n3 : 0 < side3 r X Y (1 - z - 2 * g * x) (2 * x)) :
    IsRupert (Finset.univ.image (cap x z p)) := by
  have hrr : r = rad g t := by rw [rad, ← hr2, Real.sqrt_sq hr.le]
  have hL0 : 0 < L := by linarith only [hL, hY0, hY1]
  -- the outer quadrilateral as a function of `t`
  let ρ : ℝ → ℝ := rad g
  let U' : ℝ → ℝ := fun s => cU g s f (ρ s) L
  let X' : ℝ → ℝ := fun s => cX x z g s f (ρ s) L
  let Y' : ℝ → ℝ := fun s => cY x z s
  have hρ0 : ∀ s, ρ s ≠ 0 := fun s => (rad_pos hg hg' s).ne'
  have hρ : Continuous ρ := by unfold ρ rad; fun_prop
  have hU' : Continuous U' := by unfold U' cU; fun_prop (disch := exact hρ0)
  have hX' : Continuous X' := by unfold X' cX; fun_prop (disch := exact hρ0)
  have hY' : Continuous Y' := by unfold Y' cY; fun_prop
  have eρ : ρ t = r := hrr.symm
  have eU : U' t = U := by rw [hU, hrr]
  have eX : X' t = X := by rw [hX, hrr]
  have eY : Y' t = Y := hY.symm
  have near : ∀ {F : ℝ → ℝ} (_ : Continuous F), 0 < F t → ∀ᶠ s in 𝓝[>] t, 0 < F s := fun {F} hF h =>
    (hF.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have c1 : ∀ u v, Continuous fun s => side1 (ρ s) L (U' s) u v := fun u v => by unfold side1; fun_prop
  have c2 : ∀ u v, Continuous fun s => side2 (ρ s) (U' s) (X' s) (Y' s) u v := fun u v => by unfold side2; fun_prop
  have c3 : ∀ u v, Continuous fun s => side3 (ρ s) (X' s) (Y' s) u v := fun u v => by unfold side3; fun_prop
  have hs0 : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  obtain ⟨s, ⟨⟨⟨hts', hs1⟩, a0, a1⟩, a2, b2, b3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := (((hs0.and
    (near (F := fun s => 4 * r * f - L * (t + s)) (by fun_prop) (by linarith only [ht]))).and
    ((near hY' (eY.symm ▸ hY0)).and (near (F := fun s => U' s * Y' s - X' s) (by fun_prop) (by rw [eU, eX, eY]; linarith only [hUX])))).and
    ((near (F := fun s => 1 - Y' s) (by fun_prop) (by rw [eY]; linarith only [hY1])).and
    ((near (c2 (1 - g) 1) (by simpa only [eρ, eU, eX, eY] using j2)).and (near (c3 (1 - g) 1) (by simpa only [eρ, eX, eY] using j3))))).and
    (((near (c1 (1 - x - g * (x + z)) (x + z)) (by simpa only [eρ, eU] using m1)).and
      ((near (c2 (1 - x - g * (x + z)) (x + z)) (by simpa only [eρ, eU, eX, eY] using m2)).and
        (near (c3 (1 - x - g * (x + z)) (x + z)) (by simpa only [eρ, eX, eY] using m3)))).and
    ((near (c1 (1 - z - 2 * g * x) (2 * x)) (by simpa only [eρ, eU] using n1)).and
      ((near (c2 (1 - z - 2 * g * x) (2 * x)) (by simpa only [eρ, eU, eX, eY] using n2)).and
        (near (c3 (1 - z - 2 * g * x) (2 * x)) (by simpa only [eρ, eX, eY] using n3))))) |>.exists
  have b1 : 0 < side1 (ρ s) L (U' s) (1 - g) 1 :=
    side1_increases hg hr hr2 hL0 (rad_pos hg hg' s) (rad_sq hg hg' s) hts' (by linarith only [ht0, hts']) (by linarith only [hs1])
      (hU ▸ j1)
  have rs := rad_pos hg hg' s
  clear near c1 c2 c3
  change 0 < ρ s at rs
  -- the shift
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ s * X' s / Y' s + 1 := ⟨_, rfl⟩
  have near : ∀ {F : ℝ → ℝ} (_ : Continuous F), 0 < F 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε := fun {F} hF h =>
    (hF.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have c1 : ∀ u v, Continuous fun ε : ℝ => side1 (ρ s) L (U' s) (u + κ * ε) (v + ε) := fun u v => by unfold side1; fun_prop
  have c2 : ∀ u v, Continuous fun ε : ℝ => side2 (ρ s) (U' s) (X' s) (Y' s) (u + κ * ε) (v + ε) := fun u v => by unfold side2; fun_prop
  have c3 : ∀ u v, Continuous fun ε : ℝ => side3 (ρ s) (X' s) (Y' s) (u + κ * ε) (v + ε) := fun u v => by unfold side3; fun_prop
  have inside : ∀ u v : ℝ, 0 < v → 0 < side1 (ρ s) L (U' s) u v → 0 < side2 (ρ s) (U' s) (X' s) (Y' s) u v →
      0 < side3 (ρ s) (X' s) (Y' s) u v → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside (ρ s) L (U' s) (X' s) (Y' s) (u + κ * ε) (v + ε) := by
    intro u v h0 h1 h2 h3
    filter_upwards [near (F := fun ε => v + ε) (by fun_prop) (by simpa using h0), near (c1 u v) (by simpa using h1),
      near (c2 u v) (by simpa using h2), near (c3 u v) (by simpa using h3)] with ε h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have low : ∀ u : ℝ, 0 ≤ u → 0 < side1 (ρ s) L (U' s) u 0 → 0 < side2 (ρ s) (U' s) (X' s) (Y' s) u 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside (ρ s) L (U' s) (X' s) (Y' s) (u + κ * ε) (0 + ε) := by
    intro u hu h1 h2
    filter_upwards [self_mem_nhdsWithin, near (c1 u 0) (by simpa using h1), near (c2 u 0) (by simpa using h2)] with ε h0 h1 h2
    have h0' : 0 < ε := h0
    refine ⟨by linarith only [h0'], h1, h2, ?_⟩
    have e : side3 (ρ s) (X' s) (Y' s) (u + κ * ε) (0 + ε) = Y' s * u + Y' s * ε := by
      rw [hκ]; unfold side3; field_simp; ring
    rw [e]; positivity
  obtain ⟨ε, ⟨i0, i1⟩, i2, i3, i4⟩ := (((low 0 le_rfl (by unfold side1; linarith only [hL, hY0, hY1])
    (by unfold side2; linarith only [a1])).and
    (low 1 zero_le_one (by unfold side1; linarith only [hL]) (by unfold side2; linarith only [a1, a2]))).and
    ((inside _ _ one_pos b1 b2 b3).and ((inside _ _ hs d1 d2 d3).and (inside _ _ (by linarith only [hx]) e1 e2 e3)))).exists
  refine isRupert_of_slacks (r := ρ s) hp hg hg' rs (rad_sq hg hg' s) hL0 hL2 (κ * ε) ε fun q hq => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  exacts [i0, i1, i2, i3, i4]

/-! ## Smaller values of `z` -/

set_option maxHeartbeats 800000 in
/-- **All solids below a closed fit are Rupert.** The conditions `j`, `m`, `n` say that the points `(1-g,1)`, `(1-x-g(x+z), x+z)`, `(1-z-2gx, 2x)` of
the inner pentagon do not lie beyond the three sides `side1`, `side3`, `side2`, in this order. Then the solids with the same `x`, `g` and a smaller
`z' > (2x-1)(L-1)` are Rupert. -/
theorem isRupert_below [DecidableEq ℝ³] {x z z' g t f r L U X Y : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g ≤ 0) (hg' : 0 < 1 + 2 * g)
    (hx : 1 / 2 < x) (hx1 : x < 1) (hzx : z ≤ x) (hr : 0 < r) (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2)
    (hL : 1 < L) (hL2 : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2)) (hU : U = cU g t f r L) (hX : X = cX x z g t f r L) (hY : Y = cY x z t)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (ht : L * t < 2 * r * f) (hXz : ((1 - g) / 2 * t + (1 + 2 * g) / 3) * f ≤ L / 2 * r)
    (hU1 : U ≤ 1 - g) (hUX : X < U * Y) (hgX : 0 < g * Y + r * X) (hrx : 2 * x * r ≤ 1) (hrs : r * (x + z) ≤ Y)
    (j : 0 ≤ side1 r L U (1 - g) 1) (m : 0 ≤ side3 r X Y (1 - x - g * (x + z)) (x + z)) (n : 0 ≤ side2 r U X Y (1 - z - 2 * g * x) (2 * x))
    (hz' : (2 * x - 1) * (L - 1) < z') (hzz : z' < z) : IsRupert (Finset.univ.image (cap x z' p)) := by
  have hz0 : 0 < z' := lt_trans (mul_pos (by linarith only [hx]) (by linarith only [hL])) hz'
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = z - z' := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith only [hzz, hδ]
  obtain ⟨D, hD⟩ : ∃ D, D = L / 2 - ((1 - g) / 2 * t + (1 + 2 * g) / 3) * f / r := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD, sub_nonneg, div_le_iff₀ hr]; exact hXz
  obtain ⟨X', hX'⟩ : ∃ X', X' = cX x z' g t f r L := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = cY x z' t := ⟨_, rfl⟩
  have eX : X' = X - D * δ := by rw [hX', hX, hD, hδ]; unfold cX; ring
  have eY : Y' = Y + (1 / 3 - t) * δ := by rw [hY', hY, hδ]; unfold cY; ring
  have hr1 : r < 1 := by linarith only [hrx, mul_pos (show 0 < 2 * x - 1 by linarith only [hx]) hr]
  have hY0 : 0 < Y := lt_of_lt_of_le (mul_pos hr (by linarith only [hx, hx1, hzz, hz0])) hrs
  have hX0 : 0 < X := by
    have : 0 < r * X := by linarith only [hgX, mul_nonneg (neg_nonneg.2 hg) hY0.le]
    exact pos_of_mul_pos_right this hr.le
  have hU0 : 0 < U := pos_of_mul_pos_left (hX0.trans hUX) hY0.le
  have hXX : X' ≤ X := by rw [eX]; linarith only [mul_nonneg hD0 hδ0.le]
  have hYY : Y ≤ Y' := by rw [eY]; linarith only [mul_nonneg (sub_nonneg.2 ht1) hδ0.le]
  have hY0' : 0 < Y' := by linarith only [hY0, hYY]
  have hY1' : Y' < 1 := by
    have : Y' ≤ x := by
      rw [hY']; unfold cY
      linarith only [mul_nonneg (show 0 ≤ 2 * x + z' - 1 by linarith only [hx, hz0]) (sub_nonneg.2 ht1)]
    linarith only [hx1, this]
  have hUX' : X' < U * Y' := by linarith only [hUX, hXX, mul_le_mul_of_nonneg_left hYY hU0.le]
  have hUY' : U * Y' < U := by linarith only [mul_pos hU0 (sub_pos.2 hY1')]
  have hL2' : L < 2 := by
    have : L ^ 2 < 2 ^ 2 := by
      rw [hL2]; linarith only [hg', hx, hx1, mul_nonneg (show 0 ≤ 1 - g by linarith only [hg, hx, hx1]) (sq_nonneg f)]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  -- the point `(1-g,1)`
  have j3 : 0 < side3 r X' Y' (1 - g) 1 := by
    have h1 : X' < (1 - g) * Y' := lt_of_lt_of_le hUX' (mul_le_mul_of_nonneg_right hU1 hY0'.le)
    have h2 : 0 < (1 - g) * Y' := mul_pos (by linarith only [hg, hx, hx1]) hY0'
    unfold side3
    linarith only [mul_pos hr (sub_pos.2 h1), mul_pos (sub_pos.2 hr1) h2]
  have j2 : 0 < side2 r U X' Y' (1 - g) 1 := by
    have h1 := mul_pos (sub_pos.2 hr1) (sub_pos.2 (hUX'.trans hUY'))
    have h2 := mul_nonneg (sub_nonneg.2 hU1) (sub_pos.2 hY1').le
    unfold side2
    linarith only [h1, h2]
  -- the point `(1-x-g(x+z'), x+z')`
  have m3 : 0 < side3 r X' Y' (1 - x - g * (x + z')) (x + z') := by
    have e : side3 r X' Y' (1 - x - g * (x + z')) (x + z') = side3 r X Y (1 - x - g * (x + z)) (x + z) +
        δ * ((g * Y + r * X) + (1 - x - g * (x + z')) * (1 / 3 - t) + r * (x + z') * D) := by
      have : z = z' + δ := by linarith only [hδ]
      rw [eX, eY, this]; unfold side3; ring
    rw [e]
    have h1 : 0 ≤ (1 - x - g * (x + z')) * (1 / 3 - t) :=
      mul_nonneg (by linarith only [hx1, mul_nonneg (neg_nonneg.2 hg) (show 0 ≤ x + z' by linarith only [hx, hx1, hz0])])
        (by linarith only [ht1])
    have h2 : 0 ≤ r * (x + z') * D := mul_nonneg (mul_nonneg hr.le (by linarith only [hx, hx1, hz0])) hD0
    have := mul_pos hδ0 (show 0 < (g * Y + r * X) + (1 - x - g * (x + z')) * (1 / 3 - t) + r * (x + z') * D by linarith only [hgX, h1, h2])
    linarith only [m, this]
  have m2 : 0 < side2 r U X' Y' (1 - x - g * (x + z')) (x + z') := by
    have e : Y' * side2 r U X' Y' (1 - x - g * (x + z')) (x + z') =
        (1 - Y') * side3 r X' Y' (1 - x - g * (x + z')) (x + z') + (U * Y' - X') * (Y' - r * (x + z')) := by
      unfold side2 side3; ring
    refine pos_of_mul_pos_right (a := Y') ?_ hY0'.le
    rw [e]
    have h1 : r * (x + z') ≤ Y' := by linarith only [hrs, hYY, mul_pos hr (sub_pos.2 hzz)]
    have := mul_pos (sub_pos.2 hY1') m3
    have := mul_nonneg (sub_pos.2 hUX').le (sub_nonneg.2 h1)
    linarith
  have hW : r * (L - U) ≤ L - (1 - g) := by unfold side1 at j; linarith only [j]
  have m1 : 0 < side1 r L U (1 - x - g * (x + z')) (x + z') := by
    have h1 := mul_le_mul_of_nonneg_right hW (show 0 ≤ x + z' by linarith only [hx, hx1, hz0])
    have h2 : (x + z' - 1) * (L - 1) < x := by
      linarith only [mul_pos (show 0 < x by linarith only [hx, hx1]) (sub_pos.2 hL2'),
        mul_pos (show 0 < 1 - z' by linarith only [hx1, hzx, hzz]) (sub_pos.2 hL)]
    unfold side1
    linarith only [h1, h2]
  -- the point `(1-z'-2gx, 2x)`
  have n1 : 0 < side1 r L U (1 - z' - 2 * g * x) (2 * x) := by
    have h1 := mul_le_mul_of_nonneg_right hW (show 0 ≤ 2 * x by linarith only [hx, hx1])
    unfold side1
    linarith only [hz', h1]
  have n3 : 0 < side3 r X' Y' (1 - z' - 2 * g * x) (2 * x) := by
    have e : side3 r X' Y' (1 - z' - 2 * g * x) (2 * x) = side3 r X' Y' (1 - x - g * (x + z')) (x + z') + (x - z') * side3 r X' Y' (1 - g) 1 := by
      unfold side3; ring
    rw [e]
    have := mul_pos (show 0 < x - z' by linarith only [hzx, hzz]) j3
    linarith only [m3, this]
  have n2 : 0 < side2 r U X' Y' (1 - z' - 2 * g * x) (2 * x) := by
    have e : (1 - Y) * side2 r U X' Y' (1 - z' - 2 * g * x) (2 * x) = (1 - Y') * side2 r U X Y (1 - z - 2 * g * x) (2 * x) +
        (1 - Y) * (1 - Y') * δ + (1 - 2 * x * r) * ((1 - Y) * (X - X') + (Y' - Y) * (U - X)) := by
      have : z = z' + δ := by linarith only [hδ]
      rw [this]; unfold side2; ring
    have hY1 : 0 < 1 - Y := by linarith only [hYY, hY1']
    refine pos_of_mul_pos_right (a := 1 - Y) ?_ hY1.le
    rw [e]
    have hUX1 : X < U := by linarith only [hUX, mul_pos hU0 hY1]
    have h1 := mul_nonneg (sub_pos.2 hY1').le n
    have h2 := mul_pos (mul_pos hY1 (sub_pos.2 hY1')) hδ0
    have h3 := mul_nonneg (sub_nonneg.2 hrx) (add_nonneg (mul_nonneg hY1.le (sub_nonneg.2 hXX)) (mul_nonneg (sub_nonneg.2 hYY) (sub_pos.2 hUX1).le))
    linarith only [h1, h2, h3]
  exact isRupert_of_fit hp (by linarith only [hg, hx, hx1]) hg' hr hr2 hL hL2 hU hX' hY' ht0 ht hY0' hY1' hUX' (by linarith only [hx, hx1,
    hz0]) (by linarith only [hx, hx1]) j j2 j3 m1 m2 m3 n1 n2 n3

/-! ## The inner `w 1`, `w 2` at the outer `w 1` -/

/-- Two linear equations for `L` and `f` imply the equation of `L`. -/
theorem sq_of_equations {g t f r L : ℝ} (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2)
    (e1 : (1 - r / 2) * L + 3 * (1 - g) / 2 * t * f = 1 - g) (e2 : (2 / 3 - t / 2) * L + r * f = 1)
    (hd : (1 - r / 2) * r - 3 * (1 - g) / 2 * t * (2 / 3 - t / 2) ≠ 0) : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2) := by
  obtain ⟨d, hdd⟩ : ∃ d, d = (1 - r / 2) * r - 3 * (1 - g) / 2 * t * (2 / 3 - t / 2) := ⟨_, rfl⟩
  rw [← hdd] at hd
  have dL : d * L = (1 - g) * r - 3 * (1 - g) / 2 * t := by rw [hdd]; linear_combination r * e1 - 3 * (1 - g) / 2 * t * e2
  have df : d * f = 1 - r / 2 - (1 - g) * (2 / 3 - t / 2) := by rw [hdd]; linear_combination (1 - r / 2) * e2 - (2 / 3 - t / 2) * e1
  have h : d ^ 2 * (L ^ 2 - 2 * (1 - g) * (1 - f ^ 2)) = 0 := by
    have e : d ^ 2 * (L ^ 2 - 2 * (1 - g) * (1 - f ^ 2)) = (d * L) ^ 2 + 2 * (1 - g) * (d * f) ^ 2 - 2 * (1 - g) * d ^ 2 := by ring
    rw [e, dL, df, hdd]
    linear_combination (-(1 - g) / 2 * r ^ 2 + 2 * (1 - g) * r - 2 * (1 - g) + 4 / 3 * (1 - g) ^ 2 - 2 * (1 - g) ^ 2 * t +
      3 / 4 * (1 - g) ^ 2 * t ^ 2) * hr2
  have := (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hd)
  linarith only [this]

/-- For `Y ≥ r (x+z)`, two equations for `L` and `f` give the equation of `L`, the condition `j` with equality, and the condition `m`. If
`Y = r (x+z)`, then the images of the inner `w 1` and `w 2` are at the outer `w 1`. -/
theorem isRupert_below_vertex [DecidableEq ℝ³] {x z z' g t f r L U X Y : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (hg : g ≤ 0) (hg' : 0 < 1 + 2 * g)
    (hx : 1 / 2 < x) (hx1 : x < 1) (hzx : z ≤ x) (hr : 0 < r) (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2)
    (e1 : (1 - r / 2) * L + 3 * (1 - g) / 2 * t * f = 1 - g) (e2 : (2 / 3 - t / 2) * L + r * f = 1)
    (hd : (1 - r / 2) * r - 3 * (1 - g) / 2 * t * (2 / 3 - t / 2) ≠ 0)
    (hL : 1 < L) (hLg : 1 - g ≤ L) (hU : U = cU g t f r L) (hX : X = cX x z g t f r L) (hY : Y = cY x z t)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (ht : L * t < 2 * r * f) (hXz : ((1 - g) / 2 * t + (1 + 2 * g) / 3) * f ≤ L / 2 * r)
    (hU1 : U ≤ 1 - g) (hUX : X < U * Y) (hgX : 0 < g * Y + r * X) (hrx : 2 * x * r ≤ 1) (hrs : r * (x + z) ≤ Y)
    (n : 0 ≤ side2 r U X Y (1 - z - 2 * g * x) (2 * x))
    (hz' : (2 * x - 1) * (L - 1) < z') (hzz : z' < z) : IsRupert (Finset.univ.image (cap x z' p)) := by
  have hz0 : 0 < z' := lt_trans (mul_pos (by linarith only [hx]) (by linarith only [hL])) hz'
  have hY0 : 0 < Y := lt_of_lt_of_le (mul_pos hr (by linarith only [hx, hzz, hz0])) hrs
  have hrU : r * U = r * L / 2 + 3 * (1 - g) / 2 * t * f := by rw [hU]; unfold cU; field_simp
  have hj : side1 r L U (1 - g) 1 = 0 := by unfold side1; linear_combination e1 + hrU
  have hL2 := sq_of_equations hr2 e1 e2 hd
  -- the horizontal distance of the inner and the outer `w 1`
  have hrX : r * X = r * (1 + z - x) / 2 * L + ((1 + x - z) * (1 - g) / 2 * t - (2 * x + z - 1) * (1 + 2 * g) / 3) * f := by
    rw [hX]; unfold cX; field_simp
  have hc : r * (1 - x - g * (x + z) - X) = (Y - r * (x + z)) * (r * (L - U)) := by
    rw [hY]; unfold cY
    linear_combination -(r * (x + z)) * e1 - r * (1 - 2 * x - z) * e2 - hrX + ((1 + x - z) / 3 + (2 * x + z - 1) * t - r * (x + z)) * hrU +
      (1 - 2 * x - z) * f * hr2
  have hUL : 0 ≤ r * (L - U) := by
    have : r * (L - U) = L - (1 - g) := by unfold side1 at hj; linarith only [e1, hrU]
    linarith only [e1, hLg, hrU]
  have hX0 : 0 < X := by
    have : 0 < r * X := by linarith only [hgX, mul_nonneg (neg_nonneg.2 hg) hY0.le]
    exact pos_of_mul_pos_right this hr.le
  have hm : 0 ≤ side3 r X Y (1 - x - g * (x + z)) (x + z) := by
    have h1 : 0 ≤ 1 - x - g * (x + z) - X :=
      nonneg_of_mul_nonneg_right (hc ▸ mul_nonneg (sub_nonneg.2 hrs) hUL) hr
    have h2 := mul_nonneg hY0.le h1
    have h3 := mul_nonneg hX0.le (sub_nonneg.2 hrs)
    unfold side3
    linarith only [h2, h3]
  exact isRupert_below hp hg hg' hx hx1 hzx hr hr2 hL hL2 hU hX hY ht0 ht1 ht hXz hU1 hUX hgX hrx hrs hj.ge hm n hz' hzz

/-! ## Numbers -/

set_option maxHeartbeats 800000 in
/-- In a box of the parameters `x, z, g, t, f`, most of the conditions hold. -/
theorem numbers {x z g t f r L : ℝ} (x0 : 79 / 100 ≤ x) (x1 : x ≤ 81 / 100) (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (z0 : 6 / 25 ≤ z) (z1 : z ≤ 7 / 25)
    (t0 : 1 / 10 ≤ t) (t1 : t ≤ 1 / 5) (f0 : 27 / 100 ≤ f) (f1 : f ≤ 11 / 25) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : 0 < L) (hL2 : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2)) :
    (29 / 50 ≤ r ∧ r ≤ 63 / 100) ∧ (63 / 50 ≤ L ∧ L ≤ 69 / 50) ∧ L * t < 2 * r * f ∧ ((1 - g) / 2 * t + (1 + 2 * g) / 3) * f ≤ L / 2 * r ∧
      cU g t f r L ≤ 1 - g ∧ cX x z g t f r L < cU g t f r L * cY x z t ∧ 0 < g * cY x z t + r * cX x z g t f r L ∧ (2 * x - 1) * (L - 1) < 6 / 25 := by
  have tt0 : 1 / 100 ≤ t ^ 2 := by nlinarith only [t0]
  have tt1 : t ^ 2 ≤ 1 / 25 := by nlinarith only [t0, t1]
  have ff0 : 729 / 10000 ≤ f ^ 2 := by nlinarith only [f0]
  have ff1 : f ^ 2 ≤ 121 / 625 := by nlinarith only [f0, f1]
  have r0 : 29 / 50 ≤ r := by
    refine le_of_sq_le ?_ hr.le
    rw [hr2]; linarith only [g0, tt0, mul_nonneg (neg_nonneg.2 g1) (sq_nonneg t)]
  have r1 : r ≤ 63 / 100 := by
    refine le_of_sq_le ?_ (by norm_num)
    rw [hr2]; linarith only [g1, mul_nonneg (show 0 ≤ 1 - g by linarith only [g1]) (sub_nonneg.2 tt1)]
  have L0 : 63 / 50 ≤ L := by
    refine le_of_sq_le ?_ hL.le
    rw [hL2]; linarith only [hr, ff1, r1, mul_nonneg (neg_nonneg.2 g1) (show 0 ≤ 1 - f ^ 2 by linarith only [hr, ff1, r1])]
  have L1 : L ≤ 69 / 50 := by
    refine le_of_sq_le ?_ (by norm_num)
    rw [hL2]; linarith only [g0, hr, r1, mul_nonneg (show 0 ≤ 1 - g by linarith only [g1, hr, r1]) (sub_nonneg.2 ff0)]
  -- `f / r`, and the products with `t`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = f / r := ⟨_, rfl⟩
  have φ0 : 3 / 7 ≤ φ := by rw [hφ, le_div_iff₀ hr]; linarith only [f0, r1]
  have φ1 : φ ≤ 22 / 29 := by rw [hφ, div_le_iff₀ hr]; linarith only [f1, r0]
  have tφ0 : 1 / 10 * (3 / 7) ≤ t * φ := mul_lo t0 φ0 (by norm_num) (by norm_num)
  have tφ1 : t * φ ≤ 1 / 5 * (22 / 29) := mul_hi t1 φ1 (by linarith only [hr, r1, φ0]) (by norm_num)
  have eU : cU g t f r L = L / 2 + 3 * (1 - g) / 2 * (t * φ) := by rw [hφ]; unfold cU; ring
  have U0 : 69 / 100 ≤ cU g t f r L := by
    rw [eU]; linarith only [hr, r1, L0, tφ0, mul_nonneg (neg_nonneg.2 g1) (show 0 ≤ t * φ by linarith only [hr, r1, tφ0])]
  have U1 : cU g t f r L ≤ 1 := by
    rw [eU]; linarith only [g0, hr, r1, L1, mul_nonneg (show 0 ≤ 1 - g by linarith only [g1, hr, r1]) (sub_nonneg.2 tφ1)]
  have Y0 : 57 / 100 ≤ cY x z t := by
    unfold cY; linarith only [x0, z1, hr, r1, mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith only [x0, z0, hr, r1]) (sub_nonneg.2 t0)]
  have Y1 : cY x z t ≤ 18 / 25 := by
    unfold cY; linarith only [x1, z0, hr, r1, mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith only [x0, z0, hr, r1]) (sub_nonneg.2 t1)]
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * x + z - 1) * (1 + 2 * g) / 3 - (1 + x - z) * (1 - g) / 2 * t := ⟨_, rfl⟩
  have k0 : 151 / 100 * (1 / 10) ≤ (1 + x - z) * t := mul_lo (by linarith only [x0, z1]) t0 (by norm_num) (by norm_num)
  have k1 : (1 + x - z) * t ≤ 157 / 100 * (1 / 5) := mul_hi (by linarith only [x1, z0]) t1 (by linarith only [t0, hr, r1]) (by norm_num)
  have k2 : 0 ≤ (1 + x - z) * t := by linarith only [hr, r1, k0]
  have N0 : 1 / 10 ≤ N := by
    rw [hN]; linarith only [x0, z0, hr, r1, k1, mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith only [x0, z0, hr,
      r1]) (show 0 ≤ g + 3 / 200 by linarith only [g0]), mul_nonneg k2 (show 0 ≤ g + 3 / 200 by linarith only [g0])]
  have N1 : N ≤ 23 / 100 := by
    rw [hN]; linarith only [x1, z1, hr, r1, k0, mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith only [x0, z0]) (neg_nonneg.2 g1),
      mul_nonneg k2 (neg_nonneg.2 g1)]
  have eX : cX x z g t f r L = (1 + z - x) / 2 * L - N * φ := by rw [hφ, hN]; unfold cX; ring
  have l0 : 43 / 200 * (63 / 50) ≤ (1 + z - x) / 2 * L := mul_lo (by linarith only [x1, z0]) L0 (by norm_num) (by norm_num)
  have l1 : (1 + z - x) / 2 * L ≤ 49 / 200 * (69 / 50) := mul_hi (by linarith only [x0, z1]) L1 hL.le (by norm_num)
  have n0 : 1 / 10 * (3 / 7) ≤ N * φ := mul_lo N0 φ0 (by norm_num) (by norm_num)
  have n1 : N * φ ≤ 23 / 100 * (22 / 29) := mul_hi N1 φ1 (by linarith only [hr, r1, φ0]) (by norm_num)
  have X0 : 9 / 100 ≤ cX x z g t f r L := by rw [eX]; linarith only [hr, r1, l0, n1]
  have X1 : cX x z g t f r L ≤ 3 / 10 := by rw [eX]; linarith only [hr, r1, l1, n0]
  refine ⟨⟨r0, r1⟩, ⟨L0, L1⟩, ?_, ?_, by linarith only [g1, U1], ?_, ?_, ?_⟩
  · have h1 : L * t ≤ 69 / 50 * (1 / 5) := mul_hi L1 t1 (by linarith only [t0, hr, r1]) (by norm_num)
    have h2 : 29 / 50 * (27 / 100) ≤ r * f := mul_lo r0 f0 (by norm_num) (by norm_num)
    linarith only [hr, r1, h1, h2]
  · have h1 : (1 - g) / 2 * t + (1 + 2 * g) / 3 ≤ 9 / 20 := by
      have := mul_hi (show (1 - g) / 2 ≤ 203 / 400 by linarith only [g0]) t1 (by linarith only [t0, hr, r1]) (by norm_num)
      linarith only [g1, hr, r1, this]
    have h2 : ((1 - g) / 2 * t + (1 + 2 * g) / 3) * f ≤ 9 / 20 * f := mul_le_mul_of_nonneg_right h1 (by linarith only [f0, hr, r1])
    have h3 : 63 / 50 * (29 / 50) ≤ L * r := mul_lo L0 r0 (by norm_num) (by norm_num)
    linarith only [f1, hr, r1, h2, h3]
  · have : 69 / 100 * (57 / 100) ≤ cU g t f r L * cY x z t := mul_lo U0 Y0 (by norm_num) (by norm_num)
    linarith only [hr, r1, eX, l1, n0, this]
  · have h1 : 29 / 50 * (9 / 100) ≤ r * cX x z g t f r L := mul_lo r0 X0 (by norm_num) (by norm_num)
    have h2 : (-g) * cY x z t ≤ 3 / 200 * (18 / 25) := mul_hi (by linarith only [g0]) Y1 (by linarith only [hr, r1, Y0]) (by norm_num)
    linarith only [hr, r1, h1, h2]
  · have := mul_hi (show 2 * x - 1 ≤ 31 / 50 by linarith only [x1]) (show L - 1 ≤ 19 / 50 by linarith only [L1])
      (by linarith only [hr, r1, L0]) (by norm_num)
    linarith only [hr, r1, this]

/-- **Solids below a closed fit, with numbers.** Six inequalities remain, and the solids go down to `z' = 6/25`. -/
theorem isRupert_below_num [DecidableEq ℝ³] {x z z' g t f r L U X Y : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p)
    (x0 : 79 / 100 ≤ x) (x1 : x ≤ 81 / 100) (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (z1 : z ≤ 7 / 25)
    (t0 : 1 / 10 ≤ t) (t1 : t ≤ 1 / 5) (f0 : 27 / 100 ≤ f) (f1 : f ≤ 11 / 25) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2) (hL : 0 < L) (hL2 : L ^ 2 = 2 * (1 - g) * (1 - f ^ 2))
    (hU : U = cU g t f r L) (hX : X = cX x z g t f r L) (hY : Y = cY x z t) (hrx : 2 * x * r ≤ 1) (hrs : r * (x + z) ≤ Y)
    (j : 0 ≤ side1 r L U (1 - g) 1) (m : 0 ≤ side3 r X Y (1 - x - g * (x + z)) (x + z)) (n : 0 ≤ side2 r U X Y (1 - z - 2 * g * x) (2 * x))
    (hz' : 6 / 25 ≤ z') (hzz : z' < z) : IsRupert (Finset.univ.image (cap x z' p)) := by
  obtain ⟨-, ⟨L0, -⟩, a1, a2, a3, a4, a5, a6⟩ := numbers x0 x1 g0 g1 (hz'.trans hzz.le) z1 t0 t1 f0 f1 hr hr2 hL hL2
  subst hU hX hY
  exact isRupert_below hp g1 (by linarith only [g0]) (by linarith only [x0, z1, hz', hzz])
    (by linarith only [x1, z1, hz', hzz]) (by linarith only [x0, z1, hz', hzz]) hr hr2 (by linarith only [z1, hz', hzz,
    L0]) hL2 rfl rfl rfl (by linarith only [z1, t0, hz', hzz]) (by linarith only [z1, t1, hz', hzz])
    a1 a2 a3 a4 a5 hrx hrs j m n (by linarith only [hz', a6]) hzz

/-- The same with the two equations of `isRupert_below_vertex`. Three inequalities remain. -/
theorem isRupert_below_vertex_num [DecidableEq ℝ³] {x z z' g t f r L U X Y : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p)
    (x0 : 79 / 100 ≤ x) (x1 : x ≤ 81 / 100) (g0 : -3 / 200 ≤ g) (g1 : g ≤ 0) (z1 : z ≤ 7 / 25)
    (t0 : 1 / 10 ≤ t) (t1 : t ≤ 1 / 5) (f0 : 27 / 100 ≤ f) (f1 : f ≤ 11 / 25) (hr : 0 < r)
    (hr2 : r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2)
    (e1 : (1 - r / 2) * L + 3 * (1 - g) / 2 * t * f = 1 - g) (e2 : (2 / 3 - t / 2) * L + r * f = 1)
    (hU : U = cU g t f r L) (hX : X = cX x z g t f r L) (hY : Y = cY x z t) (hrx : 2 * x * r ≤ 1) (hrs : r * (x + z) ≤ Y)
    (n : 0 ≤ side2 r U X Y (1 - z - 2 * g * x) (2 * x))
    (hz' : 6 / 25 ≤ z') (hzz : z' < z) : IsRupert (Finset.univ.image (cap x z' p)) := by
  have rr0 : (29 / 50) ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith only [g0, z1, t0, hz', hzz, mul_nonneg (neg_nonneg.2 g1) (sq_nonneg t)]
  have rr1 : r ^ 2 ≤ (63 / 100) ^ 2 := by
    rw [hr2]; linarith only [g1, z1, hz', hzz, mul_nonneg (show 0 ≤ 1 - g by linarith only [g1])
      (show 0 ≤ 1 / 25 - t ^ 2 by nlinarith only [t0, t1])]
  have r0 : 29 / 50 ≤ r := le_of_sq_le rr0 hr.le
  have r1 : r ≤ 63 / 100 := le_of_sq_le rr1 (by norm_num)
  have hL : 0 < L := by
    have h1 : r * f ≤ 63 / 100 * (11 / 25) := mul_hi r1 f1 (by linarith only [z1, f0, hz', hzz]) (by norm_num)
    exact pos_of_mul_pos_right (a := 2 / 3 - t / 2) (by linarith only [z1, e2, hz', hzz, h1]) (by linarith only [z1, t1, hz', hzz])
  have hd : (1 - r / 2) * r - 3 * (1 - g) / 2 * t * (2 / 3 - t / 2) ≠ 0 := by
    have h1 : 2 / 5 ≤ (1 - r / 2) * r := by nlinarith only [z1, hr, hz', hzz, rr0, rr1]
    have h2 : t * (2 / 3 - t / 2) ≤ 1 / 5 * (2 / 3) := mul_hi t1 (by linarith only [z1, t0, hz', hzz])
      (by linarith only [z1, t1, hz', hzz]) (by norm_num)
    have h3 : 0 ≤ t * (2 / 3 - t / 2) := mul_nonneg (by linarith only [z1, t0, hz', hzz]) (by linarith only [z1, t1, hz', hzz])
    have h4 : (1 - g) * (t * (2 / 3 - t / 2)) ≤ 203 / 200 * (1 / 5 * (2 / 3)) := mul_hi (by linarith only [g0]) h2 h3 (by norm_num)
    exact ne_of_gt (by linarith only [z1, hz', hzz, rr1, r0, h4])
  obtain ⟨-, ⟨L0, -⟩, a1, a2, a3, a4, a5, a6⟩ :=
    numbers x0 x1 g0 g1 (hz'.trans hzz.le) z1 t0 t1 f0 f1 hr hr2 hL (sq_of_equations hr2 e1 e2 hd)
  subst hU hX hY
  exact isRupert_below_vertex hp g1 (by linarith only [g0, z1, hz', hzz]) (by linarith only [x0, z1, hz', hzz])
    (by linarith only [x1, z1, hz', hzz]) (by linarith only [x0, z1, hz', hzz]) hr hr2 e1 e2 hd (by linarith only [z1, hz', hzz, L0])
    (by linarith only [g0, z1, hz', hzz, L0]) rfl rfl rfl
    (by linarith only [z1, t0, hz', hzz]) (by linarith only [z1, t1, hz', hzz]) a1 a2 a3 a4 a5 hrx hrs n (by linarith only [hz', a6]) hzz

/-! ## A box of Rupert solids -/

set_option maxHeartbeats 800000 in
/-- A box of solids below the closed fits with `t = 29/200`, `f = 707/2000`. -/
theorem isRupert_box [DecidableEq ℝ³] {x z g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (x0 : 161 / 200 ≤ x) (x1 : x ≤ 8051 / 10000)
    (z0 : 6 / 25 ≤ z) (z1 : z ≤ 51 / 200) (g0 : -1 / 20000 ≤ g) (g1 : g ≤ 0) : IsRupert (Finset.univ.image (cap x z p)) := by
  have hr := rad_pos (g := g) (by linarith only [g1]) (by linarith only [g0]) (29 / 200)
  have hr2 := rad_sq (g := g) (by linarith only [g1]) (by linarith only [g0]) (29 / 200)
  generalize rad g (29 / 200) = r at hr hr2
  have hs : 0 < 2 * (1 - g) * (1 - (707 / 2000 : ℝ) ^ 2) := by norm_num; linarith only [g1]
  have hL := Real.sqrt_pos.2 hs
  have hL2 := Real.sq_sqrt hs.le
  generalize √(2 * (1 - g) * (1 - (707 / 2000 : ℝ) ^ 2)) = L at hL hL2
  have r0 : 6040 / 10000 ≤ r := by refine le_of_sq_le ?_ hr.le; rw [hr2]; linarith only [g0]
  have r1 : r ≤ 60405 / 100000 := by refine le_of_sq_le ?_ (by norm_num); rw [hr2]; linarith only [g1]
  have L0 : 13228 / 10000 ≤ L := by refine le_of_sq_le ?_ hL.le; rw [hL2]; linarith only [g1, hr, r1]
  have L1 : L ≤ 1323 / 1000 := by refine le_of_sq_le ?_ (by norm_num); rw [hL2]; linarith only [g0, hr, r1]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = 707 / 2000 / r := ⟨_, rfl⟩
  have φ0 : 5852 / 10000 ≤ φ := by rw [hφ, le_div_iff₀ hr]; linarith only [hr, r1]
  have φ1 : φ ≤ 5853 / 10000 := by rw [hφ, div_le_iff₀ hr]; linarith only [hr, r0]
  have gφ : 0 ≤ (-g) * φ := mul_nonneg (by linarith only [g1]) (by linarith only [hr, r1, φ0])
  have gφ' : (-g) * φ ≤ 1 / 20000 * (5853 / 10000) := mul_hi (by linarith only [g0]) φ1 (by linarith only [hr, r1, φ0]) (by norm_num)
  obtain ⟨U, hU⟩ : ∃ U, U = cU g (29 / 200) (707 / 2000) r L := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = cX x (2551 / 10000) g (29 / 200) (707 / 2000) r L := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cY x (2551 / 10000) (29 / 200) := ⟨_, rfl⟩
  have eU : U = L / 2 + 87 / 400 * (1 - g) * φ := by rw [hU, hφ]; unfold cU; ring
  have U0 : 7886 / 10000 ≤ U := by rw [eU]; linarith only [hr, r1, L0, φ0, gφ]
  have U1 : U ≤ 7889 / 10000 := by rw [eU]; linarith only [hr, r1, L1, φ1, gφ']
  have Y0 : 64206 / 100000 ≤ Y := by rw [hY]; unfold cY; linarith only [x0, hr, r1]
  have Y1 : Y ≤ 64215 / 100000 := by rw [hY]; unfold cY; linarith only [x1, hr, r1]
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * x + 2551 / 10000 - 1) * (1 + 2 * g) / 3 - (1 + x - 2551 / 10000) * (1 - g) / 2 * (29 / 200) := ⟨_, rfl⟩
  have xg : 0 ≤ (-g) * x := mul_nonneg (by linarith only [g1]) (by linarith only [x0, hr, r1])
  have xg' : (-g) * x ≤ 1 / 20000 * (8051 / 10000) := mul_hi (by linarith only [g0]) x1 (by linarith only [x0, hr, r1]) (by norm_num)
  have N0 : 1759 / 10000 ≤ N := by rw [hN]; linarith only [x0, g1, hr, r1, xg']
  have N1 : N ≤ 1761 / 10000 := by rw [hN]; linarith only [x1, g0, hr, r1, xg]
  have eX : X = (1 + 2551 / 10000 - x) / 2 * L - N * φ := by rw [hX, hφ, hN]; unfold cX; ring
  have l0 : 44999 / 200000 * (13228 / 10000) ≤ (1 + 2551 / 10000 - x) / 2 * L := mul_lo (by linarith only [x1, hr, r1]) L0 (by norm_num)
    (by norm_num)
  have l1 : (1 + 2551 / 10000 - x) / 2 * L ≤ 4501 / 20000 * (1323 / 1000) := mul_hi (by linarith only [x0]) L1 hL.le (by norm_num)
  have n0 : 1759 / 10000 * (5852 / 10000) ≤ N * φ := mul_lo N0 φ0 (by norm_num) (by norm_num)
  have n1 : N * φ ≤ 1761 / 10000 * (5853 / 10000) := mul_hi N1 φ1 (by linarith only [hr, r1, φ0]) (by norm_num)
  have X0 : 1945 / 10000 ≤ X := by rw [eX]; linarith only [hr, r1, l0, n1]
  have X1 : X ≤ 19485 / 100000 := by rw [eX]; linarith only [hr, r1, l1, n0]
  have rx : 2 * x * r ≤ 8051 / 5000 * (60405 / 100000) := mul_hi (by linarith only [x1]) r1 hr.le (by norm_num)
  refine isRupert_below_num (z := 2551 / 10000) (t := 29 / 200) (f := 707 / 2000) hp (by linarith only [x0, hr, r1])
    (by linarith only [x1, hr, r1]) (by linarith only [g0, hr, r1]) g1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr hr2 hL hL2 hU hX hY (by linarith only [hr, r1, rx]) ?_ ?_ ?_ ?_ z0 (by linarith only [z1, hr, r1])
  · have := mul_hi r1 (show x + 2551 / 10000 ≤ 10602 / 10000 by linarith only [x1]) (by linarith only [x0, hr, r1]) (by norm_num)
    linarith only [hr, r1, Y0, rx]
  · have e : r * U = r * L / 2 + 87 / 400 * (1 - g) * (707 / 2000) := by rw [hU]; unfold cU; field_simp; ring
    have h : r * L ≤ 60405 / 100000 * L := mul_le_mul_of_nonneg_right r1 hL.le
    unfold side1
    linarith only [g0, hr, r1, L0, e, h]
  · have h1 : r * X ≤ 60405 / 100000 * (19485 / 100000) := mul_hi r1 X1 (by linarith only [hr, r1, eX, l0, n1]) (by norm_num)
    have h2 : r * X * (x + 2551 / 10000) ≤ 60405 / 100000 * (19485 / 100000) * (10602 / 10000) :=
      mul_hi h1 (by linarith only [x1]) (by linarith only [x0, hr, r1]) (by norm_num)
    have h3 : 64206 / 100000 * (1949 / 10000) ≤ Y * (1 - x - g * (x + 2551 / 10000)) := mul_lo Y0 (by linarith only [x1, g1, xg])
      (by norm_num) (by norm_num)
    unfold side3
    linarith only [hr, r1, h2, h3]
  · have h1 : -(441 / 10000) ≤ 1 - 2551 / 10000 - 2 * g * x - U := by linarith only [hr, r1, L1, φ1, gφ', eU, xg]
    have h2 : -(441 / 10000) * (35794 / 100000) ≤ (1 - 2551 / 10000 - 2 * g * x - U) * (1 - Y) := by
      have a := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - Y by linarith only [hr, r1, Y1])
      linarith only [Y0, a]
    have h3 : 59375 / 100000 * (2735 / 100000) ≤ (U - X) * (1 - 2 * x * r) :=
      mul_lo (by linarith only [hr, r1, L0, φ0, gφ, eU, eX, l1, n0]) (by linarith only [hr, r1, rx]) (by norm_num) (by norm_num)
    have e : side2 r U X Y (1 - 2551 / 10000 - 2 * g * x) (2 * x) =
        (1 - 2551 / 10000 - 2 * g * x - U) * (1 - Y) + (U - X) * (1 - 2 * x * r) := by unfold side2; ring
    rw [e]
    linarith only [hr, r1, h2, h3]

end ClosedFitBelow
