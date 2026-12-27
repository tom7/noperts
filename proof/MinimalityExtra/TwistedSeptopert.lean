module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadowLevel

/-!
# Turning the base triangle of the Septopert

The solids here have a vertex `O` on an axis and two triangles around the axis, at two lower levels: `A₁ A₂ A₃` and below it
`B₁ B₂ B₃`. If `B` is turned about the axis, the solid keeps its third-turn symmetry and loses its mirrors.

Look along the side `A₂ A₃`. The shadow is a pentagon with corners `O, A, B₁, B₂, A₁`; here `A₂` and `A₃` have the same shadow
`A`, and `B₃` is on the side `B₁ B₂`. The points `O` and `A₁` have the same depth. For the solid with mirrors, `B₁` has this depth too. The
turn moves `B₁` out of the mirror plane, to the same side as `B₂`. Now the corners of the shadow except `O`
and `A₁` can be made higher than `O` and `A₁` by a tilt that hides one of `A₂`, `A₃`. The motion moves high points in one direction `u`,
which is inward at `A`, `B₁`, `B₂`, and it takes care of `O` and `A₁` by a small motion of the plane.

`Shadow` collects what is used about the solid, in coordinates `X`, `Z` in the plane and the depth `D`. The three cases are:

* The angle at `O` is acute (`Shadow.acute`): A small tilt makes the edge `O A₁` shorter, so `O` and `A₁` can be moved inward.
* It is a right angle (`Shadow.right`): The same, but `u` is slightly outside the angle at `A`, and a small
  turn about `A₁` corrects this.
* It is obtuse (`Shadow.obtuse`): A small turn about `A₁` moves `O` inward.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

@[expose] public section

namespace MinimalityExtra.TwistedSeptopert

/-! ### The plane -/

/-- A vector in the open angle between `a` and `b` is negative on every normal of the corner with the sides `a` and `b`. -/
theorem neg_of_cone {a₁ a₂ b₁ b₂ u₁ u₂ x z : ℝ} (hn : x ≠ 0 ∨ z ≠ 0) (ha : a₁ * x + a₂ * z ≤ 0)
    (hb : b₁ * x + b₂ * z ≤ 0) (h1 : 0 < a₁ * u₂ - a₂ * u₁) (h2 : 0 < u₁ * b₂ - u₂ * b₁)
    (h3 : 0 < a₁ * b₂ - a₂ * b₁) : u₁ * x + u₂ * z < 0 := by
  by_contra hc
  push Not at hc
  have e : (a₁ * b₂ - a₂ * b₁) * (u₁ * x + u₂ * z) =
      (u₁ * b₂ - u₂ * b₁) * (a₁ * x + a₂ * z) + (a₁ * u₂ - a₂ * u₁) * (b₁ * x + b₂ * z) := by ring
  have k0 := mul_nonneg h3.le hc
  have k1 := mul_nonpos_of_nonneg_of_nonpos h2.le ha
  have k2 := mul_nonpos_of_nonneg_of_nonpos h1.le hb
  have ha0 := (mul_eq_zero.1 (show (u₁ * b₂ - u₂ * b₁) * (a₁ * x + a₂ * z) = 0 by linarith)).resolve_left h2.ne'
  have hb0 := (mul_eq_zero.1 (show (a₁ * u₂ - a₂ * u₁) * (b₁ * x + b₂ * z) = 0 by linarith)).resolve_left h1.ne'
  have hx := (mul_eq_zero.1 (show (a₁ * b₂ - a₂ * b₁) * x = 0 by linear_combination b₂ * ha0 - a₂ * hb0)).resolve_left h3.ne'
  have hz := (mul_eq_zero.1 (show (a₁ * b₂ - a₂ * b₁) * z = 0 by linear_combination a₁ * hb0 - b₁ * ha0)).resolve_left h3.ne'
  exact hn.elim (· hx) (· hz)

theorem eventually_pos {F : ℝ → ℝ} (hF : Continuous F) (h : 0 < F 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F t :=
  (hF.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-! ### The frame -/

/-- The point with plane coordinates `X`, `Z` and depth `D`. -/
noncomputable def pt (c e f d : ℝ³) (X D Z : ℝ) : ℝ³ := c + X • e + D • d + Z • f

/-- The solid `O A₁ A₂ A₃ B₁ B₂ B₃`, seen along `d`. The vectors `e`, `f`, `d` are perpendicular and `e`, `f` have the same
length: this is the content of `he` and `hf`. The condition `face` says that `B₁` is below the plane `O A₂ A₃`. -/
structure Shadow (V : Finset ℝ³) (c e f d : ℝ³) (l h k p q m E D₁ D₂ D₃ : ℝ) : Prop where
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
  q1 : q < 1
  face : 2 * h * p < h + k

namespace Shadow

variable {V : Finset ℝ³} {c e f d : ℝ³} {l h k p q m E D₁ D₂ D₃ : ℝ}

theorem ed (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : ⟪e, d⟫ = 0 := by
  have := inner_cross_left d f
  rw [S.hf, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 S.hl)

theorem fd (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : ⟪f, d⟫ = 0 := by
  have := inner_cross_left d e
  rw [S.he, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left S.hl

theorem fe (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : ⟪f, e⟫ = 0 := by
  have := inner_cross_right d e
  rw [S.he, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left S.hl

theorem ff (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : ⟪f, f⟫ = ⟪e, e⟫ := by
  have h1 : ⟪Minimality.cross d e, f⟫ = -⟪Minimality.cross d f, e⟫ := by
    simp only [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [S.he, S.hf, real_inner_smul_left, real_inner_smul_left] at h1
  exact mul_left_cancel₀ S.hl (by linarith)

theorem ee (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : 0 < ⟪e, e⟫ := real_inner_self_pos.2 S.he0

theorem hd (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : d ≠ 0 := by
  rintro rfl
  have h1 : Minimality.cross (0 : ℝ³) e = 0 := by ext i; fin_cases i <;> simp [Minimality.cross]
  have h2 := S.he
  rw [h1] at h2
  have h3 : f = 0 := (smul_eq_zero.1 h2.symm).resolve_left S.hl
  have h4 := S.ff
  rw [h3, inner_zero_left] at h4
  exact S.ee.ne h4

theorem det (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) : Minimality.det3 e f d ≠ 0 := by
  have h1 : Minimality.det3 e f d = ⟪Minimality.cross d e, f⟫ := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, S.he, real_inner_smul_left, S.ff]
  exact mul_ne_zero S.hl S.ee.ne'

theorem hdet (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) :
    Minimality.det3 (pt c e f d 1 0 0 - pt c e f d 0 0 h) (pt c e f d (-1 / 2) E 0 - pt c e f d 0 0 h) d ≠ 0 := by
  have h1 : Minimality.det3 (pt c e f d 1 0 0 - pt c e f d 0 0 h) (pt c e f d (-1 / 2) E 0 - pt c e f d 0 0 h) d =
      -(3 / 2 * h) * Minimality.det3 e f d := by
    simp only [pt, Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [h1]
  have := S.h0
  exact mul_ne_zero (by simp; positivity) S.det

theorem ne (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {n : ℝ³} (hn : ‖n‖ = 1) (hnd : ⟪n, d⟫ = 0) :
    ⟪n, e⟫ ≠ 0 ∨ ⟪n, f⟫ ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨r, s, t, h⟩ := EdgeShadow.exists_coords S.det n
  have h3 : ⟪n, n⟫ = 0 := by
    nth_rw 2 [h]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hnd, hc.1, hc.2]
    ring
  rw [inner_self_eq_zero.1 h3, norm_zero] at hn
  exact zero_ne_one hn

end Shadow

theorem pt_sub (c e f d : ℝ³) (X D Z X' D' Z' : ℝ) :
    pt c e f d X D Z - pt c e f d X' D' Z' = (X - X') • e + (D - D') • d + (Z - Z') • f := by
  unfold pt; module

theorem inner_pt {n c e f d : ℝ³} (hnd : ⟪n, d⟫ = 0) (X D Z : ℝ) :
    ⟪n, pt c e f d X D Z⟫ = ⟪n, c⟫ + (X * ⟪n, e⟫ + Z * ⟪n, f⟫) := by
  unfold pt
  rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hnd]
  ring

namespace Shadow

variable {V : Finset ℝ³} {c e f d : ℝ³} {l h k p q m E D₁ D₂ D₃ : ℝ}

/-- The turn in the plane. -/
theorem turn (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (ρ X D Z : ℝ) :
    (ρ / l) • Minimality.cross d (X • e + D • d + Z • f) = (-(ρ * Z)) • e + (ρ * X) • f := by
  have h1 : Minimality.cross d (X • e + D • d + Z • f) = X • Minimality.cross d e + Z • Minimality.cross d f := by
    ext i; fin_cases i <;> simp [Minimality.cross] <;> ring
  have hl := S.hl
  rw [h1, S.he, S.hf, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2 <;> field_simp

theorem inner_turn (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (n : ℝ³) (ρ X D Z : ℝ) :
    ρ / l * ⟪n, Minimality.cross d (X • e + D • d + Z • f)⟫ = -(ρ * Z) * ⟪n, e⟫ + ρ * X * ⟪n, f⟫ := by
  rw [← real_inner_smul_right, S.turn, inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem depth (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (X D Z : ℝ) :
    ⟪X • e + D • d + Z • f, d⟫ = D * ⟪d, d⟫ := by
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, S.ed, S.fd]
  ring

theorem tilt (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (X D Z s : ℝ) :
    ⟪X • e + D • d + Z • f, (⟪d, d⟫ / ⟪e, e⟫) • (e + s • f)⟫ = ⟪d, d⟫ * (X + Z * s) := by
  have h1 : ⟪d, e⟫ = 0 := by rw [real_inner_comm]; exact S.ed
  have h2 : ⟪d, f⟫ = 0 := by rw [real_inner_comm]; exact S.fd
  have h3 : ⟪e, f⟫ = 0 := by rw [real_inner_comm]; exact S.fe
  have := S.ee.ne'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3, S.fe, S.ff]
  field_simp
  ring

/-- `B₃` is over or under a point of the side `B₁ B₂`. -/
theorem hideB₃ (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) :
    ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, 0 < s ∧ y - pt c e f d m (-D₃) (-k) = s • d := by
  have h1 := S.pm
  have h2 := S.mq
  have h3 := S.D₁0
  have h4 := S.D₂0
  have h5 := S.D₃0
  have hpq : 0 < p + q := by linarith
  have ha : 0 < (q - m) / (p + q) := div_pos (by linarith) hpq
  have hb : 0 < (m + p) / (p + q) := div_pos (by linarith) hpq
  have hab : (q - m) / (p + q) + (m + p) / (p + q) = 1 := by field_simp; ring
  refine ⟨((q - m) / (p + q)) • pt c e f d (-p) D₁ (-k) + ((m + p) / (p + q)) • pt c e f d q D₂ (-k),
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ S.hB₁) (subset_convexHull ℝ _ S.hB₂) ha.le hb.le hab,
    (q - m) / (p + q) * D₁ + (m + p) / (p + q) * D₂ + D₃, by positivity, ?_⟩
  have e1 : m = -p + (m + p) / (p + q) * (p + q) := by field_simp; ring
  have e2 : (q - m) / (p + q) = 1 - (m + p) / (p + q) := by linarith only [hab]
  rw [e2]
  generalize (m + p) / (p + q) = t at e1
  rw [e1]
  unfold pt
  module

/-- The normals at the corners of the shadow. If `n` is maximal at `x`, then `x = B₃` and `n` is the normal of the side `B₁ B₂`, or `x`
is one of the other vertices, and `n` satisfies the inequalities given by the two sides at `x`. -/
theorem corners (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {n : ℝ³} (hnd : ⟪n, d⟫ = 0) {x : ℝ³}
    (hx : x ∈ V) (hmax : ∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) (hne : ⟪n, e⟫ ≠ 0 ∨ ⟪n, f⟫ ≠ 0) :
    (x = pt c e f d 0 0 h ∧ -1 / 2 * ⟪n, e⟫ + -h * ⟪n, f⟫ ≤ 0 ∧ 1 * ⟪n, e⟫ + -h * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d 1 0 0 ∧ -1 * ⟪n, e⟫ + h * ⟪n, f⟫ ≤ 0 ∧ (q - 1) * ⟪n, e⟫ + -k * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d (-1 / 2) (-E) 0 ∧ (1 / 2 - p) * ⟪n, e⟫ + -k * ⟪n, f⟫ ≤ 0 ∧ 1 / 2 * ⟪n, e⟫ + h * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d (-1 / 2) E 0 ∧ (1 / 2 - p) * ⟪n, e⟫ + -k * ⟪n, f⟫ ≤ 0 ∧ 1 / 2 * ⟪n, e⟫ + h * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d (-p) D₁ (-k) ∧ (p + q) * ⟪n, e⟫ + 0 * ⟪n, f⟫ ≤ 0 ∧ (p - 1 / 2) * ⟪n, e⟫ + k * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d q D₂ (-k) ∧ (1 - q) * ⟪n, e⟫ + k * ⟪n, f⟫ ≤ 0 ∧ -(p + q) * ⟪n, e⟫ + 0 * ⟪n, f⟫ ≤ 0) ∨
    (x = pt c e f d m (-D₃) (-k) ∧ ⟪n, e⟫ = 0 ∧ ⟪n, f⟫ < 0) := by
  have o1 := hmax _ S.hO
  have o2 := hmax _ S.hA₁
  have o3 := hmax _ S.hA₂
  have o4 := hmax _ S.hB₁
  have o5 := hmax _ S.hB₂
  rw [inner_pt hnd] at o1 o2 o3 o4 o5
  rcases S.cover x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner_pt hnd] at o1 o2 o3 o4 o5
  · exact Or.inl ⟨rfl, by linarith, by linarith only [o2]⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith only [o4], by linarith only [o1]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith only [o4], by linarith only [o1]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))))
    have h1 := S.pm
    have h2 := S.mq
    have hX : ⟪n, e⟫ = 0 := by
      apply le_antisymm
      · by_contra hc
        push Not at hc
        linarith only [o5, mul_pos (sub_pos.2 h2) hc]
      · by_contra hc
        push Not at hc
        linarith [mul_neg_of_pos_of_neg (show 0 < m + p by linarith only [h1]) hc]
    refine ⟨hX, lt_of_le_of_ne ?_ (hne.resolve_left (not_not.2 hX))⟩
    rw [hX] at o1
    by_contra hc
    push Not at hc
    linarith [mul_pos (add_pos S.h0 S.k0) hc]

/-! ### The two kinds of motions, in the coordinates of the plane -/

/-- `hasInwardMotion_of_turn` for this shadow. The tilt is in the direction `(1, s)`, high points move in the direction `(1, μ)`,
the turn is about `A₁` with speed `ρ`, and the shift is `(-η, 0)`. -/
theorem of_turn (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {s μ ρ η : ℝ} (hs : 0 < s) (hη : 0 < η) (hρ : 0 < ρ)
    (hO : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → -1 / 2 * x + -h * z ≤ 0 → 1 * x + -h * z ≤ 0 →
      -(ρ * h) * x + -ρ * z < 0 ∨ (2 * h ^ 2 = 1 ∧
        (-1 + h * s) * (x + μ * z) + 2 * h * ρ * E * (⟪d, d⟫ / ⟪e, e⟫) * (x + s * z) - η * x < 0))
    (hA₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 →
      x + s * z < 0 ∨ -E * (x + μ * z) - 3 / 2 * ρ * z < 0)
    (hA₃ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 →
      0 < x + s * z ∨ E * (x + μ * z) - 3 / 2 * ρ * z < 0)
    (hB₁ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (p + q) * x + 0 * z ≤ 0 → (p - 1 / 2) * x + k * z ≤ 0 →
      D₁ * (x + μ * z) + ρ * (k * x - (p + 1) * z) < 0)
    (hB₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 - q) * x + k * z ≤ 0 → -(p + q) * x + 0 * z ≤ 0 →
      D₂ * (x + μ * z) + ρ * (k * x + (q - 1) * z) < 0) :
    HasInwardMotion V := by
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 S.hd
  have hN := S.ee
  have hg : 0 < ⟪d, d⟫ / ⟪e, e⟫ := div_pos hD hN
  refine hasInwardMotion_of_turn (o := pt c e f d 1 0 0) (d := d) (u := (1 / ⟪d, d⟫) • (e + μ • f))
    (v := (⟪d, d⟫ / ⟪e, e⟫) • (e + s • f)) (t := (-η) • e) (ρ := ρ / l) S.hd S.hO S.hA₁ S.hA₃ S.hdet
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
  have cancel : ∀ a b : ℝ, a * ⟪d, d⟫ * (1 / ⟪d, d⟫ * b) = a * b := fun a b => by field_simp
  have cancel' : ∀ a b : ℝ, ⟪d, d⟫ * a * (1 / ⟪d, d⟫ * b) = a * b := fun a b => by field_simp
  rcases S.corners hnd hx hmax hne with ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ |
    ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩
  · right
    rcases hO _ _ hne k1 k2 with H | ⟨hh, H⟩
    · left
      rw [iu, pt_sub, S.depth, S.inner_turn]
      linarith only [H]
    · right
      have h0 := S.h0
      have hE := S.E0
      refine ⟨by rw [pt_sub, S.depth]; ring, _, S.hA₃, 2 * h * ρ, 2 * h * ρ * E, by positivity, ?_, ?_⟩
      · rw [pt_sub, S.turn, pt_sub]
        have : ρ * h * h * 2 = ρ := by linear_combination ρ * hh
        match_scalars <;> linarith only [this]
      · rw [iu, iv, pt_sub, S.tilt, cancel', real_inner_smul_right]
        linarith only [H]
  · right; right
    refine ⟨by rw [sub_self, inner_zero_left], _, S.hA₁, 0, 0, le_rfl, ?_, ?_⟩
    · rw [pt_sub, S.turn]; module
    · rw [sub_self, inner_zero_left, show ⟪n, (-η) • e⟫ = -η * ⟪n, e⟫ from real_inner_smul_right _ _ _]
      have : -1 * ⟪n, e⟫ + 0 * ⟪n, f⟫ < 0 := neg_of_cone hne k1 k2 (by linarith [S.h0]) (by linarith [S.k0])
        (by linarith [S.k0, mul_pos S.h0 (sub_pos.2 S.q1)])
      have h1 : 0 < η * ⟪n, e⟫ := mul_pos hη (by linarith)
      linarith
  · rcases hA₂ _ _ hne k1 k2 with H | H
    · left
      refine ⟨_, subset_convexHull ℝ _ S.hA₃, 2 * E, by unfold pt; module, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith only [S.E0]) (mul_neg_of_pos_of_neg hg H)
    · right; left
      rw [iu, pt_sub, S.depth, S.inner_turn, cancel]
      linarith only [H]
  · rcases hA₃ _ _ hne k1 k2 with H | H
    · left
      refine ⟨_, subset_convexHull ℝ _ S.hA₂, -(2 * E), by unfold pt; module, ?_⟩
      rw [iv]
      exact mul_neg_of_neg_of_pos (by linarith only [S.E0]) (mul_pos hg H)
    · right; left
      rw [iu, pt_sub, S.depth, S.inner_turn, cancel]
      linarith only [H]
  · right; left
    rw [iu, pt_sub, S.depth, S.inner_turn, cancel]
    linarith only [hB₁ _ _ hne k1 k2]
  · right; left
    rw [iu, pt_sub, S.depth, S.inner_turn, cancel]
    linarith [hB₂ _ _ hne k1 k2]
  · left
    obtain ⟨y, hy, r, hr, e1⟩ := S.hideB₃
    refine ⟨y, hy, r, e1, ?_⟩
    rw [iv, k1, zero_add]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hg (mul_neg_of_pos_of_neg hs k2))

/-- `hasInwardMotion_of_tilt` for this shadow. Here the turn about `A₁`, with speed `ρ`, is as small as the tilt. -/
theorem of_tilt (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {s μ ρ η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hO : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → -1 / 2 * x + -h * z ≤ 0 → 1 * x + -h * z ≤ 0 →
      (-1 + h * s) * (x + μ * z) + (-(ρ * h) * x + -ρ * z) - η * x < 0)
    (hA₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 → x + s * z < 0)
    (hA₃ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 / 2 - p) * x + -k * z ≤ 0 → 1 / 2 * x + h * z ≤ 0 → x + μ * z < 0)
    (hB₁ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (p + q) * x + 0 * z ≤ 0 → (p - 1 / 2) * x + k * z ≤ 0 → x + μ * z < 0)
    (hB₂ : ∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → (1 - q) * x + k * z ≤ 0 → -(p + q) * x + 0 * z ≤ 0 → x + μ * z < 0) :
    HasInwardMotion V := by
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 S.hd
  have hN := S.ee
  have hg : 0 < ⟪d, d⟫ / ⟪e, e⟫ := div_pos hD hN
  refine hasInwardMotion_of_tilt (a := pt c e f d 1 0 0) (d := d) (u := (1 / ⟪d, d⟫) • (e + μ • f))
    (v := (⟪d, d⟫ / ⟪e, e⟫) • (e + s • f)) (t := (-η) • e) (ρ := ρ / l) S.hd S.hO S.hA₁ S.hA₃ S.hdet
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
  have cancel' : ∀ a b : ℝ, ⟪d, d⟫ * a * (1 / ⟪d, d⟫ * b) = a * b := fun a b => by field_simp
  have hD' : 0 < 1 / ⟪d, d⟫ := by positivity
  have high : ∀ X D Z : ℝ, 0 < D → ⟪n, e⟫ + μ * ⟪n, f⟫ < 0 →
      0 < ⟪pt c e f d X D Z - pt c e f d 1 0 0, d⟫ ∧ ⟪n, (1 / ⟪d, d⟫) • (e + μ • f)⟫ < 0 := fun X D Z h1 h2 => by
    rw [iu, pt_sub, S.depth, sub_zero]
    exact ⟨mul_pos h1 hD, mul_neg_of_pos_of_neg hD' h2⟩
  rcases S.corners hnd hx hmax hne with ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩ |
    ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩
  · right; right; left
    refine ⟨by rw [pt_sub, S.depth]; ring, ?_⟩
    rw [iu, pt_sub, S.tilt, cancel', S.inner_turn, real_inner_smul_right]
    linarith only [hO _ _ hne k1 k2]
  · right; right; left
    refine ⟨by rw [sub_self, inner_zero_left], ?_⟩
    have : -1 * ⟪n, e⟫ + 0 * ⟪n, f⟫ < 0 := neg_of_cone hne k1 k2 (by linarith only [S.h0]) (by linarith [S.k0])
      (by linarith only [S.k0, mul_pos S.h0 (sub_pos.2 S.q1)])
    rw [iu, pt_sub, S.tilt, cancel', S.inner_turn, real_inner_smul_right]
    linarith [mul_neg_of_pos_of_neg hη this]
  · left
    refine ⟨_, subset_convexHull ℝ _ S.hA₃, 2 * E, by unfold pt; module, ?_⟩
    rw [iv]
    exact mul_neg_of_pos_of_neg (by linarith only [S.E0]) (mul_neg_of_pos_of_neg hg (hA₂ _ _ hne k1 k2))
  · exact Or.inr (Or.inl (high _ _ _ S.E0 (hA₃ _ _ hne k1 k2)))
  · exact Or.inr (Or.inl (high _ _ _ S.D₁0 (hB₁ _ _ hne k1 k2)))
  · exact Or.inr (Or.inl (high _ _ _ S.D₂0 (hB₂ _ _ hne k1 k2)))
  · left
    obtain ⟨y, hy, r, hr, e1⟩ := S.hideB₃
    refine ⟨y, hy, r, e1, ?_⟩
    rw [iv, k1, zero_add]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hg (mul_neg_of_pos_of_neg hs k2))

/-! ### The three cases -/

/-- A direction `(1, a)` that is not steeper than `O A` is inside the angle at `A`. -/
theorem slope (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2 * h) :
    0 < (1 / 2 - p) * a + k := by
  rcases le_or_gt p (1 / 2) with hp | hp
  · linarith [mul_nonneg (sub_nonneg.2 hp) ha.le, S.k0]
  · linarith only [mul_le_mul_of_nonneg_left ha' (sub_pos.2 hp).le, S.face]

/-- The angle at `O` is acute. -/
theorem acute (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (hh : 1 < 2 * h ^ 2) (hT : k < 2 * h * (1 - q)) :
    HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have q1 := sub_pos.2 S.q1
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  obtain ⟨μ, hμ, hμ2⟩ : ∃ μ, max (k / (1 - q)) (1 / h) < μ ∧ μ < 2 * h :=
    exists_between (max_lt (by rw [div_lt_iff₀ q1]; exact hT) (by rw [div_lt_iff₀ h0]; linarith only [hh]))
  have m1 : k < μ * (1 - q) := (div_lt_iff₀ q1).1 ((le_max_left _ _).trans_lt hμ)
  have m2 : 1 < μ * h := (div_lt_iff₀ h0).1 ((le_max_right _ _).trans_lt hμ)
  have m0 : 0 < μ := by by_contra hc; nlinarith only [h0, m2, hc]
  have w1 := S.slope m0 hμ2.le
  have hs : 0 < 1 / (2 * h) := by positivity
  have hs2 : 1 / (2 * h) < 2 * h := by rw [div_lt_iff₀ (by positivity)]; linarith only [hh]
  have w2 := S.slope hs hs2.le
  have hsh : h * (1 / (2 * h)) = 1 / 2 := by field_simp
  have cA : 0 < (1 / 2 - p) * h - -k * (1 / 2) := by linarith only [S.face]
  set κ := (μ * h - 1) / (2 * (1 + h ^ 2)) with hκ
  have κ0 : 0 < κ := div_pos (by linarith only [m2]) (by positivity)
  have κe : κ * (2 * (1 + h ^ 2)) = μ * h - 1 := by rw [hκ]; field_simp
  refine S.of_tilt (s := 1 / (2 * h)) (μ := μ) (ρ := -μ / 2 + κ * h) (η := κ) hs κ0 ?_ ?_ ?_ ?_ ?_
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 0) (u₂ := -(κ * h)) hne h1 h2 (by nlinarith only [h0, κ0]) (by nlinarith only [h0, κ0])
      (by linarith only [h0])
    rw [hsh]
    have e1 : -1 / 2 - (-μ / 2 + κ * h) * h = κ := by linear_combination (-1 / 2) * κe
    have e2 : (-1 + 1 / 2) * (x + μ * z) + (-((-μ / 2 + κ * h) * h) * x + -(-μ / 2 + κ * h) * z) - κ * x =
        (-1 / 2 - (-μ / 2 + κ * h) * h - κ) * x - κ * h * z := by ring
    rw [e2, e1]
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := 1 / (2 * h)) hne h1 h2 (by linarith only [w2]) (by linarith only [hs2]) cA
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := μ) hne h1 h2 (by linarith only [w1]) (by linarith only [hμ2]) cA
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := μ) hne h1 h2 (by linarith only [mul_pos pq m0]) (by linarith only [w1])
      (by linarith only [mul_pos pq k0])
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := μ) hne h1 h2 (by linarith only [m1]) (by linarith only [mul_pos pq m0])
      (by linarith only [mul_pos pq k0])
    linarith only [this]

/-- The angle at `O` is a right angle, as in the Septopert. -/
theorem right (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (hh : 2 * h ^ 2 = 1) (hT : k < 2 * h * (1 - q)) :
    HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have q1 := sub_pos.2 S.q1
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  have w := S.slope (a := 2 * h) (by positivity) le_rfl
  have w' := S.slope (a := h) h0 (by linarith only [h0])
  have cA : 0 < (1 / 2 - p) * h - -k * (1 / 2) := by linarith only [w]
  set g := ⟪d, d⟫ / ⟪e, e⟫ with hg
  have g0 : 0 < g := div_pos (real_inner_self_pos.2 S.hd) S.ee
  -- `u = (1, 2 h + t)`, `ρ = E t`
  have a1 := eventually_pos (F := fun t => h / 2 - h * (2 * h * (E * t) * E * g) + h * (t / (8 * h)) + (2 * h + t) / 2 -
    2 * h * (E * t) * E * g * h) (by fun_prop) (by simp; positivity)
  have a2 := eventually_pos (F := fun t => (1 / 2 - p) * (E * (2 * h + t) - 3 / 2 * (E * t)) + k * E) (by fun_prop)
    (by have := mul_pos E0 w; simp only [mul_zero, add_zero, sub_zero]; linarith only [this])
  have a3 := eventually_pos (F := fun t => D₁ * (2 * h + t) - E * t * (p + 1)) (by fun_prop) (by simp; positivity)
  have a4 := eventually_pos (F := fun t => (D₁ + E * t * k) * k - (D₁ * (2 * h + t) - E * t * (p + 1)) * (p - 1 / 2))
    (by fun_prop) (by have := mul_pos D₁0 w; simp only [mul_zero, add_zero, sub_zero, zero_mul]; linarith only [this])
  have a5 := eventually_pos (F := fun t => (1 - q) * (D₂ * (2 * h + t) + E * t * (q - 1)) - k * (D₂ + E * t * k))
    (by fun_prop) (by have := mul_pos D₂0 (sub_pos.2 hT); simp only [mul_zero, add_zero, zero_mul]; linarith only [this])
  have a6 := eventually_pos (F := fun t => D₂ * (2 * h + t) + E * t * (q - 1)) (by fun_prop) (by simp; positivity)
  obtain ⟨t, ⟨a1, a2, a3, a4, a5, a6⟩, t0⟩ := ((a1.and (a2.and (a3.and (a4.and (a5.and a6))))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace t0 : 0 < t := t0
  have hη : h * (t / (8 * h)) = t / 8 := by field_simp
  refine S.of_turn (s := h) (μ := 2 * h + t) (ρ := E * t) (η := t / (8 * h)) h0 (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_
  · intro x z hne h1 h2
    refine Or.inr ⟨hh, ?_⟩
    rw [← hg]
    have hG : 0 < 2 * h * (E * t) * E * g := by positivity
    generalize 2 * h * (E * t) * E * g = G at a1 hG
    have hGh := mul_pos hG h0
    have e0 : -1 + h * h = -1 / 2 := by linarith only [hh]
    have := neg_of_cone (u₁ := -1 / 2 + G - t / (8 * h)) (u₂ := -(2 * h + t) / 2 + G * h) hne h1 h2
      (by linarith only [t0, hη, hGh]) (by linarith only [a1]) (by linarith only [h0])
    rw [e0]
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := 1) (u₂ := h) hne h1 h2 (by linarith only [k0, cA]) (by linarith only [h0]) cA
    left; linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := E) (u₂ := E * (2 * h + t) - 3 / 2 * (E * t)) hne h1 h2 (by linarith only [a2])
      (by linarith only [mul_pos E0 t0]) cA
    right; linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := D₁ + E * t * k) (u₂ := D₁ * (2 * h + t) - E * t * (p + 1)) hne h1 h2
      (by linarith only [mul_pos pq a3]) (by linarith only [a4]) (by linarith only [mul_pos pq k0])
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := D₂ + E * t * k) (u₂ := D₂ * (2 * h + t) + E * t * (q - 1)) hne h1 h2
      (by linarith only [a5]) (by linarith only [mul_pos pq a6]) (by linarith only [mul_pos pq k0])
    linarith only [this]

/-- The angle at `O` is obtuse. Here the tilt is such that the edge `A₂ A₃` has the direction `(1, μ)`. Both of its ends can be on the rim. -/
theorem obtuse (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃) (hh : 2 * h ^ 2 < 1) (hP : p + q < 3 / 2) :
    HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have q1 := sub_pos.2 S.q1
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  have cA : 0 < (1 / 2 - p) * h - -k * (1 / 2) := by linarith [S.face]
  obtain ⟨μ, hμ, w⟩ : ∃ μ, max (2 * h) (k / (1 - q)) < μ ∧ 0 < (1 / 2 - p) * μ + k := by
    have hM : 0 < max (2 * h) (k / (1 - q)) := lt_max_of_lt_left (by positivity)
    rcases le_or_gt p (1 / 2) with hp | hp
    · exact ⟨max (2 * h) (k / (1 - q)) + 1, by linarith only [q1, pq, hp], by
        linarith only [k0, mul_nonneg (sub_nonneg.2 hp) (add_pos hM one_pos).le]⟩
    · have hp' := sub_pos.2 hp
      obtain ⟨μ, h1, h2⟩ := exists_between (show max (2 * h) (k / (1 - q)) < k / (p - 1 / 2) from
        max_lt (by rw [lt_div_iff₀ hp']; linarith [S.face]) (div_lt_div_of_pos_left k0 hp' (by linarith only [hP])))
      rw [lt_div_iff₀ hp'] at h2
      exact ⟨μ, h1, by linarith only [h2]⟩
  have m1 : k < μ * (1 - q) := (div_lt_iff₀ q1).1 ((le_max_right _ _).trans_lt hμ)
  have m2 : 2 * h < μ := (le_max_left _ _).trans_lt hμ
  have m0 : 0 < μ := by linarith only [h0, m2]
  have a2 := eventually_pos (F := fun t => (1 / 2 - p) * (E * μ - 3 / 2 * t) + k * E) (by fun_prop)
    (by have := mul_pos E0 w; simp only [mul_zero, sub_zero]; linarith only [this])
  have a3 := eventually_pos (F := fun t => D₁ * μ - t * (p + 1)) (by fun_prop) (by simp; positivity)
  have a4 := eventually_pos (F := fun t => (D₁ + t * k) * k - (D₁ * μ - t * (p + 1)) * (p - 1 / 2))
    (by fun_prop) (by have := mul_pos D₁0 w; simp only [add_zero, sub_zero, zero_mul]; linarith only [this])
  have a5 := eventually_pos (F := fun t => (1 - q) * (D₂ * μ + t * (q - 1)) - k * (D₂ + t * k))
    (by fun_prop) (by have := mul_pos D₂0 (sub_pos.2 m1); simp only [add_zero, zero_mul]; linarith only [this])
  have a6 := eventually_pos (F := fun t => D₂ * μ + t * (q - 1)) (by fun_prop) (by simp; positivity)
  obtain ⟨t, ⟨a2, a3, a4, a5, a6⟩, t0⟩ := ((a2.and (a3.and (a4.and (a5.and a6)))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace t0 : 0 < t := t0
  refine S.of_turn (s := μ) (μ := μ) (ρ := t) (η := 1) m0 one_pos t0 ?_ ?_ ?_ ?_ ?_
  · intro x z hne h1 h2
    left
    exact neg_of_cone hne h1 h2 (by nlinarith only [hh, t0]) (by nlinarith) (by linarith only [h0])
  · intro x z hne h1 h2
    rcases lt_or_ge (x + μ * z) 0 with H | H
    · exact Or.inl H
    · right
      have := neg_of_cone (a₁ := -1) (a₂ := -μ) (u₁ := -E) (u₂ :=
        -E * μ - 3 / 2 * t) hne (by linarith only [H]) h2 (by linarith only [t0])
        (by linarith only [t0, mul_pos E0 (sub_pos.2 m2)]) (by linarith only [m2])
      linarith only [this]
  · intro x z hne h1 h2
    rcases lt_or_ge 0 (x + μ * z) with H | H
    · exact Or.inl H
    · right
      have := neg_of_cone (b₁ := 1) (b₂ := μ) (u₁ := E) (u₂ := E * μ - 3 / 2 * t) hne h1 (by linarith only [H]) (by linarith only [a2])
        (by linarith only [t0]) (by linarith only [w])
      linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := D₁ + t * k) (u₂ := D₁ * μ - t * (p + 1)) hne h1 h2
      (by linarith only [mul_pos pq a3]) (by linarith only [a4]) (by linarith only [mul_pos pq k0])
    linarith only [this]
  · intro x z hne h1 h2
    have := neg_of_cone (u₁ := D₂ + t * k) (u₂ := D₂ * μ + t * (q - 1)) hne h1 h2
      (by linarith only [a5]) (by linarith only [mul_pos pq a6]) (by linarith only [mul_pos pq k0])
    linarith only [this]

/-- The three cases together. If the angle at `O` is obtuse, the condition of the other cases implies `p + q < 3 / 2`. -/
theorem hasInwardMotion (S : Shadow V c e f d l h k p q m E D₁ D₂ D₃)
    (hc : k < 2 * h * (1 - q) ∨ (2 * h ^ 2 < 1 ∧ p + q < 3 / 2)) : HasInwardMotion V := by
  rcases hc with hT | ⟨h1, h2⟩
  · rcases lt_trichotomy (2 * h ^ 2) 1 with hh | hh | hh
    · refine S.obtuse hh ?_
      by_contra hc
      push Not at hc
      nlinarith [S.face, S.h0]
    · exact S.right hh hT
    · exact S.acute hh hT
  · exact S.obtuse h1 h2

end Shadow

/-! ### The Septopert -/

/-- The turned Septopert, if `a < w < b` are the coordinates of a vertex of the base triangle. The number `δ` is the orientation. -/
theorem septopert_aux {V : Finset ℝ³} {a w b δ : ℝ} (h1 : a < w) (h2 : w < b) (hs : a + w + b = -5)
    (hq : a ^ 2 + w ^ 2 + b ^ 2 = 41) (hδ : δ = 1 ∨ δ = -1) {B₁ B₂ B₃ : ℝ³}
    (hB : (δ = 1 ∧ B₁ = !₂[b, w, a] ∧ B₂ = !₂[a, b, w] ∧ B₃ = !₂[w, a, b]) ∨
      (δ = -1 ∧ B₁ = !₂[b, a, w] ∧ B₂ = !₂[a, w, b] ∧ B₃ = !₂[w, b, a]))
    (hV : ∀ x, x ∈ V ↔ x = !₂[7, 7, 7] ∨ x = !₂[-7, 7, 7] ∨ x = !₂[7, -7, 7] ∨ x = !₂[7, 7, -7] ∨ x = B₁ ∨ x = B₂ ∨
      x = B₃) : HasInwardMotion V := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have ha : -7 < a := by nlinarith only [hq]
  have hb : b < 7 := by nlinarith only [h1, hs, hq, ha]
  set c : ℝ³ := !₂[7 / 3, 7 / 3, 7 / 3] with hc
  set e : ℝ³ := !₂[-28 / 3, 14 / 3, 14 / 3] with he
  set f : ℝ³ := !₂[14 * √2 / 3, 14 * √2 / 3, 14 * √2 / 3] with hf
  set d : ℝ³ := !₂[0, δ, -δ] with hd
  have pO : !₂[7, 7, 7] = pt c e f d 0 0 (√2 / 2) := by
    ext i; fin_cases i <;> simp [pt, hc, he, hf, hd] <;> linarith only [r2]
  have pA₁ : !₂[-7, 7, 7] = pt c e f d 1 0 0 := by
    ext i; fin_cases i <;> simp [pt, hc, he, hf, hd] <;> norm_num
  have δ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have pB : ∀ x y z : ℝ, x + y + z = -5 →
      !₂[x, y, z] = pt c e f d (-(3 * x + 5) / 28) (δ * (y - z) / 2) (-(3 * √2 / 7)) := by
    intro x y z h
    ext i; fin_cases i <;> simp [pt, hc, he, hf, hd]
    · linear_combination 2 * r2
    · linear_combination 2 * r2 + h / 2 - (y - z) / 2 * δ2
    · linear_combination 2 * r2 + h / 2 + (y - z) / 2 * δ2
  have pA : (!₂[7, -7, 7] = pt c e f d (-1 / 2) (-7) 0 ∧ !₂[7, 7, -7] = pt c e f d (-1 / 2) 7 0) ∨
      (!₂[7, 7, -7] = pt c e f d (-1 / 2) (-7) 0 ∧ !₂[7, -7, 7] = pt c e f d (-1 / 2) 7 0) := by
    rcases hδ with rfl | rfl
    · left; constructor <;> ext i <;> fin_cases i <;> simp [pt, hc, he, hf, hd] <;> norm_num
    · right; constructor <;> ext i <;> fin_cases i <;> simp [pt, hc, he, hf, hd] <;> norm_num
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, q1, q2, q3⟩ : ∃ D₁ D₂ D₃ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ 0 < D₃ ∧
      B₁ = pt c e f d (-((3 * b + 5) / 28)) D₁ (-(3 * √2 / 7)) ∧ B₂ = pt c e f d (-(3 * a + 5) / 28) D₂ (-(3 * √2 / 7)) ∧
      B₃ = pt c e f d (-(3 * w + 5) / 28) (-D₃) (-(3 * √2 / 7)) := by
    rcases hB with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨(w - a) / 2, (b - w) / 2, (b - a) / 2, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [pB _ _ _ (by linarith)]; congr 1 <;> ring
      · rw [pB _ _ _ (by linarith)]; congr 1; ring
      · rw [pB _ _ _ (by linarith)]; congr 1; ring
    · refine ⟨(w - a) / 2, (b - w) / 2, (b - a) / 2, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [pB _ _ _ (by linarith)]; congr 1 <;> ring
      · rw [pB _ _ _ (by linarith)]; congr 1; ring
      · rw [pB _ _ _ (by linarith)]; congr 1; ring
  have S : Shadow V c e f d (δ * √2) (√2 / 2) (3 * √2 / 7) ((3 * b + 5) / 28) (-(3 * a + 5) / 28) (-(3 * w + 5) / 28)
      7 D₁ D₂ D₃ :=
    { he := by
        ext i; fin_cases i <;> simp [Minimality.cross, he, hf, hd]
        · linear_combination (-(14 / 3) * δ) * r2
        · linear_combination (-(14 / 3) * δ) * r2
        · linear_combination (-(14 / 3) * δ) * r2
      hf := by
        ext i; fin_cases i <;> simp [Minimality.cross, he, hf, hd] <;> ring
      hl := mul_ne_zero (by rcases hδ with rfl | rfl <;> norm_num) r0.ne'
      he0 := fun h0 => by have := congrArg (fun v : ℝ³ => v 1) h0; simp [he] at this
      hO := by rw [hV, ← pO]; simp
      hA₁ := by rw [hV, ← pA₁]; simp
      hA₂ := by rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [hV, ← u1] <;> simp
      hA₃ := by rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [hV, ← u2] <;> simp
      hB₁ := by rw [hV, ← q1]; simp
      hB₂ := by rw [hV, ← q2]; simp
      cover := by
        intro x hx
        rw [hV, pO, pA₁, q1, q2, q3] at hx
        rcases pA with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rw [u1, u2] at hx <;> (clear * - hx; tauto)
      h0 := by positivity
      k0 := by positivity
      E0 := by norm_num
      D₁0 := hD₁
      D₂0 := hD₂
      D₃0 := hD₃
      pm := by linarith
      mq := by linarith only [h1]
      q1 := by linarith only [ha]
      face := by nlinarith only [h1, h2, hs, hq, r0] }
  exact S.hasInwardMotion (Or.inl (by nlinarith only [h1, h2, hs, hq, r0]))

/-- Proof of `TurnedSeptopertIsLocallyRupert`. -/
theorem turnedSeptopert {x y z : ℝ} (hs : x + y + z = -5) (hq : x ^ 2 + y ^ 2 + z ^ 2 = 41) (hxy : x ≠ y)
    (hyz : y ≠ z) (hzx : z ≠ x) :
    IsLocallyRupert ({!₂[7, 7, 7], !₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[x, y, z], !₂[y, z, x],
      !₂[z, x, y]} : Finset ℝ³) := by
  refine HasInwardMotion.isLocallyRupert ?_
  rcases hxy.lt_or_gt with h1 | h1 <;> rcases hyz.lt_or_gt with h2 | h2 <;> rcases hzx.lt_or_gt with h3 | h3
  · linarith
  · exact septopert_aux (δ := -1) h1 h2 (by linarith) (by linarith) (Or.inr rfl) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]; clear * -; tauto
  · exact septopert_aux (δ := -1) h3 h1 (by linarith) (by linarith) (Or.inr rfl) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]; clear * -; tauto
  · exact septopert_aux (δ := 1) h3 h2 (by linarith) (by linarith) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]; clear * -; tauto
  · exact septopert_aux (δ := -1) h2 h3 (by linarith) (by linarith) (Or.inr rfl) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]
  · exact septopert_aux (δ := 1) h1 h3 (by linarith) (by linarith) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]; clear * -; tauto
  · exact septopert_aux (δ := 1) h2 h1 (by linarith) (by linarith) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      fun v => by simp only [mem_insert, mem_singleton]; clear * -; tauto
  · linarith

/-- The same with an angle: The base triangle of the Septopert, turned by `θ`, where `θ` is not a multiple of 60 degrees. For
`θ = 0` the three points are the permutations of `(3, -4, -4)`. -/
theorem turnedSeptopert_angle {θ : ℝ} (hθ : Real.sin (3 * θ) ≠ 0) {b : ℝ → ℝ}
    (hb : ∀ φ, b φ = (-5 + 14 * Real.cos φ) / 3) :
    IsLocallyRupert ({!₂[7, 7, 7], !₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7],
      !₂[b θ, b (θ - 2 * Real.pi / 3), b (θ + 2 * Real.pi / 3)],
      !₂[b (θ - 2 * Real.pi / 3), b (θ + 2 * Real.pi / 3), b θ],
      !₂[b (θ + 2 * Real.pi / 3), b θ, b (θ - 2 * Real.pi / 3)]} : Finset ℝ³) := by
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have c1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have e1 : b (θ + 2 * Real.pi / 3) = (-5 + 14 * (Real.cos θ * (-1 / 2) - Real.sin θ * (√3 / 2))) / 3 := by
    rw [hb, Real.cos_add, c1, s1]
  have e2 : b (θ - 2 * Real.pi / 3) = (-5 + 14 * (Real.cos θ * (-1 / 2) + Real.sin θ * (√3 / 2))) / 3 := by
    rw [hb, Real.cos_sub, c1, s1]
  have cs := Real.sin_sq_add_cos_sq θ
  rw [Real.sin_three_mul] at hθ
  rw [e1, e2, hb θ]
  generalize Real.cos θ = C at *
  generalize Real.sin θ = s at *
  have hs : s ≠ 0 := by rintro rfl; simp at hθ
  have h3 : 3 * C ^ 2 - s ^ 2 ≠ 0 := by
    intro h0; apply hθ; linear_combination s * h0 - 3 * s * cs
  refine turnedSeptopert (by ring) (by linear_combination (98 / 9 : ℝ) * s ^ 2 * r3 + (98 / 3 : ℝ) * cs) ?_ ?_ ?_
  · intro h0; apply h3
    have : √3 * C - s = 0 := by linear_combination (√3 / 7) * h0 + s / 3 * r3
    linear_combination (√3 * C + s) * this - C ^ 2 * r3
  · intro h0; apply hs
    have : √3 * s = 0 := by linear_combination (3 / 14 : ℝ) * h0
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · intro h0; apply h3
    have : √3 * C + s = 0 := by linear_combination (-√3 / 7) * h0 - s / 3 * r3
    linear_combination (√3 * C - s) * this - C ^ 2 * r3

/-! ### All solids of this kind -/

theorem swapA {x o a b c d e f : ℝ³} (h : x = o ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) :
    x = o ∨ x = a ∨ x = c ∨ x = b ∨ x = d ∨ x = e ∨ x = f := by tauto

theorem swapB {x o a b c d e f : ℝ³} (h : x = o ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) :
    x = o ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = f ∨ x = e := by tauto

/-- The solid with the angle given by `C = cos φ` and `s = sin φ`, and `δ` for the two mirror images. -/
theorem twisted_aux {V : Finset ℝ³} {r h k C s δ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hδ : δ = 1 ∨ δ = -1)
    (hS : 0 < s) (hS' : 0 < √3 / 2 * C - 1 / 2 * s) (hface : 2 * h * (r * C) < h + k)
    (hq1 : r * (1 / 2 * C + √3 / 2 * s) < 1)
    (hc : k < 2 * h * (1 - r * (1 / 2 * C + √3 / 2 * s)) ∨ (h ^ 2 < 1 / 2 ∧ r * (√3 / 2 * C + 1 / 2 * s) < √3 / 2))
    (hV : ∀ x : ℝ³, x ∈ V ↔
      x = !₂[0, 0, h] ∨ x = !₂[1, 0, 0] ∨ x = !₂[-1 / 2, √3 / 2, 0] ∨ x = !₂[-1 / 2, -(√3 / 2), 0] ∨
      x = !₂[-(r * C), -(r * (δ * s)), -k] ∨
      x = !₂[r * (C / 2 + √3 / 2 * (δ * s)), r * (δ * s / 2 - √3 / 2 * C), -k] ∨
      x = !₂[r * (C / 2 - √3 / 2 * (δ * s)), r * (δ * s / 2 + √3 / 2 * C), -k]) : HasInwardMotion V := by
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
  have hsum : r * C + r * (C / 2 + √3 / 2 * s) = √3 * (r * (√3 / 2 * C + 1 / 2 * s)) := by
    linear_combination (-(r * C / 2)) * r3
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
  have S : Shadow _ 0 !₂[1, 0, 0] !₂[0, 0, 1] d δ h k (r * C) (r * (C / 2 + √3 / 2 * s)) (r * (C / 2 - √3 / 2 * s))
      (√3 / 2) (r * s) (r * (√3 / 2 * C - 1 / 2 * s)) (r * (√3 / 2 * C + 1 / 2 * s)) :=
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
      q1 := by linarith only [hq1]
      face := hface }
  refine S.hasInwardMotion (hc.imp (fun hT => ?_) fun hP => ⟨by linarith only [hP.1], ?_⟩)
  · rwa [show r * (C / 2 + √3 / 2 * s) = r * (1 / 2 * C + √3 / 2 * s) by ring]
  · rw [hsum]
    linarith only [r3, mul_lt_mul_of_pos_left hP.2 r0]

/-- Proof of `TwistedSeptopertIsLocallyRupert`. -/
theorem twistedSeptopert {r h k ψ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hψ : 0 < |ψ|) (hψ' : |ψ| < Real.pi / 3)
    (hface : 2 * h * (r * Real.cos ψ) < h + k)
    (hc : k < 2 * h * (1 - r * Real.cos (Real.pi / 3 - |ψ|)) ∨
      (h ^ 2 < 1 / 2 ∧ r * Real.cos (Real.pi / 6 - |ψ|) < √3 / 2)) :
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k])) := by
  refine HasInwardMotion.isLocallyRupert ?_
  have r3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √3 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨δ, φ, hδ, rfl, hφ, hφ0, hφ1⟩ : ∃ δ φ : ℝ, (δ = 1 ∨ δ = -1) ∧ ψ = δ * φ ∧ |ψ| = φ ∧ 0 < φ ∧ φ < Real.pi / 3 := by
    rcases le_total 0 ψ with h | h
    · exact ⟨1, ψ, Or.inl rfl, by ring, abs_of_nonneg h, by rwa [abs_of_nonneg h] at hψ, by rwa [abs_of_nonneg h] at hψ'⟩
    · exact ⟨-1, -ψ, Or.inr rfl, by ring, abs_of_nonpos h, by rwa [abs_of_nonpos h] at hψ,
        by rwa [abs_of_nonpos h] at hψ'⟩
  rw [hφ] at hc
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
  have hq1 : r * Real.cos (Real.pi / 3 - φ) < 1 := by
    rcases hc with hT | ⟨-, hP⟩
    · by_contra hcon
      push Not at hcon
      nlinarith only [h0, k0, hT, hcon]
    · have h1 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 6 - φ) := by
        rw [← Real.cos_abs (Real.pi / 6 - φ)]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hψ, hψ'])
          (by rw [abs_lt]; constructor <;> linarith only [hψ', hφ, hψ])
      rw [Real.cos_pi_div_six] at h1
      have h2 : r < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith only [hr, r0, hP, h1, hcon]
      nlinarith only [hr, h2, Real.cos_le_one (Real.pi / 3 - φ)]
  rw [cδ] at hface
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hS'
  rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hc hq1
  rw [Real.cos_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at hc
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
    clear * -; tauto
  exact twisted_aux hr h0 k0 hδ hS hS' hface hq1 hc hV

theorem _root_.MinimalityExtra.turnedSeptopertIsLocallyRupert : MinimalityExtra.TurnedSeptopertIsLocallyRupert :=
  fun _ _ _ hs hq hxy hyz hzx => TwistedSeptopert.turnedSeptopert hs hq hxy hyz hzx

end MinimalityExtra.TwistedSeptopert
