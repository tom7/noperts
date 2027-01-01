module

public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# Views that a tetrahedron with three caps must have

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023`, `6` on `013`. If it has no triangular
shadow, then the pentagon `1 2 5 0 6` around the vertex `3` is the outline of a view (`pentagon`). If it is not locally
Rupert, then the hexagon `1 4 2 5 3 6` around the vertex `0` is the outline of a view, or the faces `124`, `235`, `136`
are perpendicular to the base `123`, and the base has no obtuse angle (`hexagon`).

For the pentagon, let the view `u` move on the segment from `x 1 - x 3` to `x 2 - x 3`. There the signs of the linear functions
`⟪n, u⟫` for the outer normals `n` decide which faces are visible. For the hexagon, `u` is a positive combination of the three edges from `0` to the base.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace Minimality.TricappedViews

/-! ### Signs of linear functions -/

theorem eventually_pos {A : ℝ} (k : ℝ) (h : 0 < A) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * k := by
  have hc : Tendsto (fun ε : ℝ => A + ε * k) (𝓝[>] 0) (𝓝 (A + 0 * k)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  exact hc.eventually_const_lt (by simpa using h)

/-- Two linear functions on a segment, the first positive at the first end, the second at the second end. -/
theorem segment_cases {P0 P1 Q0 Q1 : ℝ} (hP : 0 < P0) (hQ : 0 < Q1) :
    (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 0 ≤ s * P0 + t * P1 ∧ 0 ≤ s * Q0 + t * Q1) ∨
      P1 < 0 ∧ Q0 < 0 ∧ Q1 * P0 < Q0 * P1 := by
  by_cases h1 : 0 ≤ P1
  · refine Or.inl ⟨Q1, |Q0| + 1, hQ, by positivity, by positivity, ?_⟩
    nlinarith [neg_abs_le Q0]
  by_cases h2 : 0 ≤ Q0
  · refine Or.inl ⟨|P1| + 1, P0, by positivity, hP, ?_, by positivity⟩
    nlinarith [neg_abs_le P1]
  push Not at h1 h2
  by_cases h3 : Q1 * P0 < Q0 * P1
  · exact Or.inr ⟨h1, h2, h3⟩
  · exact Or.inl ⟨-P1, P0, by linarith, hP, by linarith only [], by nlinarith⟩

theorem exists_big {d f : ℝ} (hd : 0 < d) (hf : 0 < f) (y z : ℝ) : ∃ T : ℝ, 0 < T ∧ y < T * d ∧ z < T * f := by
  refine ⟨1 + |y| / d + |z| / f, by positivity, ?_, ?_⟩
  · have e : (1 + |y| / d + |z| / f) * d = d + |y| + |z| / f * d := by field_simp
    have : 0 ≤ |z| / f * d := by positivity
    linarith [le_abs_self y]
  · have e : (1 + |y| / d + |z| / f) * f = f + |y| / d * f + |z| := by field_simp
    have : 0 ≤ |y| / d * f := by positivity
    linarith [le_abs_self z]

/-- Three linear functions on a triangle. Each one is positive at two corners. -/
theorem triangle_cases {a b c d e f : ℝ} (x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      ((0 < r * a + s * b - t * x ∧ 0 < -(r * y) + s * c + t * d ∧ 0 < r * e - s * z + t * f) ∨
       (r * a + s * b - t * x < 0 ∧ -(r * y) + s * c + t * d < 0 ∧ r * e - s * z + t * f < 0) ∨
       (r * a + s * b - t * x = 0 ∧ -(r * y) + s * c + t * d = 0 ∧ r * e - s * z + t * f = 0)) := by
  by_cases hx : x ≤ 0
  · obtain ⟨T, T0, h1, h2⟩ := exists_big hd hf y z
    exact ⟨1, 1, T, one_pos, one_pos, T0, Or.inl ⟨by nlinarith only [ha, hb, hx, T0], by linarith, by linarith⟩⟩
  by_cases hy : y ≤ 0
  · obtain ⟨T, T0, h1, h2⟩ := exists_big ha he x z
    exact ⟨T, 1, 1, T0, one_pos, one_pos, Or.inl ⟨by linarith, by nlinarith only [hc, hd, hy, T0], by linarith⟩⟩
  by_cases hz : z ≤ 0
  · obtain ⟨T, T0, h1, h2⟩ := exists_big hb hc x y
    exact ⟨1, T, 1, one_pos, T0, one_pos, Or.inl ⟨by linarith, by linarith, by nlinarith only [he, hf, hz, T0]⟩⟩
  push Not at hx hy hz
  by_cases h : x * y ≤ d * a
  · refine ⟨x, (e * x + f * a) / (2 * z), a, hx, by positivity, ha, Or.inl ?_⟩
    have h1 : 0 < (e * x + f * a) / (2 * z) := by positivity
    have h2 : (e * x + f * a) / (2 * z) * z = (e * x + f * a) / 2 := by field_simp
    have h3 := mul_pos he hx
    have h4 := mul_pos hf ha
    exact ⟨by linarith only [mul_pos h1 hb], by linarith only [h, mul_pos h1 hc], by linarith only [h2, h3, h4]⟩
  push Not at h
  set r := c * x + d * b with hr
  set s := x * y - d * a with hs
  set t := (r * a + s * b) / x with ht
  have r0 : 0 < r := by positivity
  have s0 : 0 < s := by linarith
  have t0 : 0 < t := by positivity
  have tx : t * x = r * a + s * b := by rw [ht]; field_simp
  have e2 : -(r * y) + s * c + t * d = 0 := by
    have : x * (-(r * y) + s * c + t * d) = 0 := by linear_combination d * tx - x * y * hr + (x * c + b * d) * hs + (x * y - a * d) * hr
    exact (mul_eq_zero.1 this).resolve_left hx.ne'
  rcases lt_trichotomy (r * e - s * z + t * f) 0 with h0 | h0 | h0
  · obtain ⟨ε, ⟨h1, h2⟩, ε0⟩ := (((eventually_pos (-1) s0).and (eventually_pos (-z) (neg_pos.2 h0))).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    exact ⟨r, s + ε * (-1), t, r0, h1, t0, Or.inr (Or.inl ⟨by linarith only [tx, mul_pos ε0 hb], by linarith only [e2, mul_pos ε0 hc],
      by linarith only [h2]⟩)⟩
  · exact ⟨r, s, t, r0, s0, t0, Or.inr (Or.inr ⟨by linarith, e2, h0⟩)⟩
  · obtain ⟨ε, h1, ε0⟩ := ((eventually_pos (-z) h0).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    exact ⟨r, s + ε, t, r0, by linarith, t0, Or.inl ⟨by linarith only [tx, mul_pos ε0 hb], by linarith only [e2, mul_pos ε0 hc],
      by linarith only [h1]⟩⟩

/-! ### Determinants -/

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem gram (F G H a b c : ℝ³) : det3 F G H * det3 a b c =
    ⟪F, a⟫ * (⟪G, b⟫ * ⟪H, c⟫ - ⟪G, c⟫ * ⟪H, b⟫) - ⟪F, b⟫ * (⟪G, a⟫ * ⟪H, c⟫ - ⟪G, c⟫ * ⟪H, a⟫) +
      ⟪F, c⟫ * (⟪G, a⟫ * ⟪H, b⟫ - ⟪G, b⟫ * ⟪H, a⟫) := by
  simp only [det3_expand, inner3]; ring

theorem det3_eq_zero {u F G H : ℝ³} (hu : u ≠ 0) (hF : ⟪F, u⟫ = 0) (hG : ⟪G, u⟫ = 0) (hH : ⟪H, u⟫ = 0) : det3 F G H = 0 := by
  by_contra h
  have h1 : det3 F G H * det3 F G H ≠ 0 := mul_ne_zero h h
  have h2 : ∀ w, det3 F G H * det3 u F w = 0 := fun w => by rw [gram, hF, hG, hH]; ring
  have h3 : ∀ w, det3 F G H * det3 u G w = 0 := fun w => by rw [gram, hF, hG, hH]; ring
  have h4 : det3 F G H * ⟪u, u⟫ = 0 := by
    have : det3 F G H * ⟪u, u⟫ = ⟪F, u⟫ * det3 u G H + ⟪G, u⟫ * det3 F u H + ⟪H, u⟫ * det3 F G u := by
      simp only [det3_expand, inner3]; ring
    rw [this, hF, hG, hH]; ring
  exact h ((mul_eq_zero.1 h4).resolve_right (real_inner_self_pos.2 hu).ne')

/-- All points on one side of the plane through `a`, `a + p`, `a + q`. -/
theorem det_same {F p q w w' : ℝ³} (hp : ⟪F, p⟫ = 0) (hq : ⟪F, q⟫ = 0) (hw : ⟪F, w⟫ < 0) (hw' : ⟪F, w'⟫ < 0) (h : det3 p q w < 0) :
    det3 p q w' < 0 := by
  have e : det3 p q w * ⟪F, w'⟫ = ⟪F, p⟫ * det3 w' q w + ⟪F, q⟫ * det3 p w' w + ⟪F, w⟫ * det3 p q w' := by
    simp only [det3_expand, inner3]; ring
  rw [hp, hq] at e
  nlinarith [mul_pos_of_neg_of_neg h hw']

/-! ### Faces and sides of the shadow -/

section
variable {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {m : ℝ³}

theorem on (h : IsOuterNormal x t m) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) : ⟪m, x i - x j⟫ = 0 := by
  rw [inner_sub_right, (h j hj i).1 hi, sub_self]

theorem off (h : IsOuterNormal x t m) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) : ⟪m, x i - x j⟫ < 0 := by
  rw [inner_sub_right]; linarith [(h j hj i).2 hi]

theorem off' (h : IsOuterNormal x t m) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∉ t := by decide) : 0 < ⟪m, x i - x j⟫ := by
  rw [inner_sub_right]; linarith [(h i hi j).2 hj]

theorem le (h : IsOuterNormal x t m) (i j : Fin 7) (hj : j ∈ t) : ⟪m, x i - x j⟫ ≤ 0 := by
  by_cases hi : i ∈ t
  · exact (on h i j hi hj).le
  · exact (off h i j hi hj).le

/-- The edge `ab` is a side of the shadow along `u`. -/
def Side (x : Fin 7 → ℝ³) (u : ℝ³) (a b : Fin 7) : Prop :=
  ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, x b - x a⟫ = 0 ∧ ∀ j, j ≠ a → j ≠ b → ⟪m, x j - x a⟫ < 0

theorem Side.symm {u : ℝ³} {a b : Fin 7} (h : Side x u a b) : Side x u b a := by
  obtain ⟨m, h1, h2, h3⟩ := h
  simp only [inner_sub_right] at h2 h3
  exact ⟨m, h1, by rw [inner_sub_right]; linarith, fun j hb ha => by rw [inner_sub_right]; linarith [h3 j ha hb]⟩

/-- An edge between a visible and a hidden face is a side of the shadow. -/
theorem side {t' : Finset (Fin 7)} {m' u : ℝ³} (h : IsOuterNormal x t m) (h' : IsOuterNormal x t' m') (hu : 0 < ⟪m, u⟫) (hu' : ⟪m', u⟫ < 0)
    (a b : Fin 7) (ht : a ∈ t ∧ b ∈ t ∧ a ∈ t' ∧ b ∈ t' ∧ ∀ j ∈ t, j ∈ t' → j = a ∨ j = b := by decide) : Side x u a b := by
  obtain ⟨ha, hb, ha', hb', hj⟩ := ht
  refine ⟨(-⟪m', u⟫) • m + ⟪m, u⟫ • m', ?_, ?_, fun j ja jb => ?_⟩ <;> simp only [inner_add_left, real_inner_smul_left]
  · ring
  · rw [on h b a hb ha, on h' b a hb' ha']; ring
  · by_cases j1 : j ∈ t
    · have j2 : j ∉ t' := fun j2 => (hj j j1 j2).elim ja jb
      nlinarith [on h j a j1 ha, off h' j a j2 ha']
    · nlinarith [off h j a j1 ha, le h' j a ha']

theorem triangular {u : ℝ³} (hu : u ≠ 0) (hx : Function.Injective x) {a b c : Fin 7} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : Side x u a b) (h2 : Side x u b c) (h3 : Side x u c a) : HasTriangularShadow (univ.image x) := by
  obtain ⟨p, p0, p1, p2⟩ := h1
  obtain ⟨q, q0, q1, q2⟩ := h2
  obtain ⟨r, r0, r1, r2⟩ := h3
  have key : ∀ (p : ℝ³) (a b : Fin 7), (∀ j, j ≠ a → j ≠ b → ⟪p, x j - x a⟫ < 0) →
      ∀ v ∈ univ.image x, v ≠ x a → v ≠ x b → 0 < ⟪-p, v - x a⟫ := by
    intro p a b h v hv va vb
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    rw [inner_neg_left]
    exact neg_pos.2 (h j (fun e => va (e ▸ rfl)) (fun e => vb (e ▸ rfl)))
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  exact TriangularShadow.hasTriangularShadow_of_planes (p := -p) (q := -q) (r := -r) (mem a) (mem b) (mem c) (hx.ne hab) (hx.ne hbc) (hx.ne hca)
    (by rw [inner_neg_left, p1, neg_zero]) (by rw [inner_neg_left, q1, neg_zero]) (by rw [inner_neg_left, r1, neg_zero])
    (key _ _ _ p2) (key _ _ _ q2) (key _ _ _ r2)
    (det3_eq_zero hu (by rw [inner_neg_left, p0, neg_zero]) (by rw [inner_neg_left, q0, neg_zero]) (by rw [inner_neg_left, r0, neg_zero]))

end

/-! ### The solid and its symmetries -/

/-- The ten faces. -/
abbrev faces : Finset (Finset (Fin 7)) :=
  {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}}

/-- The ten triangles are faces of the solid. -/
def Solid (x : Fin 7 → ℝ³) : Prop := ∀ t ∈ faces, ∃ m, IsOuterNormal x t m

theorem outer_comp {x : Fin 7 → ℝ³} (π : Equiv.Perm (Fin 7)) {t : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x (t.map π.toEmbedding) m) :
    IsOuterNormal (x ∘ π) t m := fun i hi j => by simpa using h (π i) (by simpa using hi) (π j)

theorem outer_perm {x : Fin 7 → ℝ³} (π : Equiv.Perm (Fin 7)) {t t' : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x t' m)
    (e : t.map π.toEmbedding = t' := by decide +kernel) : IsOuterNormal (x ∘ π) t m := outer_comp π (e ▸ h)

theorem Solid.comp {x : Fin 7 → ℝ³} (h : Solid x) (π : Equiv.Perm (Fin 7)) (hπ : ∀ t ∈ faces, t.map π.toEmbedding ∈ faces) : Solid (x ∘ π) :=
  fun t ht => (h _ (hπ t ht)).imp fun _ => outer_comp π

theorem Solid.injective {x : Fin 7 → ℝ³} (h : Solid x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ faces, i ∈ t ∧ j ∉ t := by decide +kernel
  obtain ⟨t, ht, hi, hj⟩ := this i j hne
  obtain ⟨m, hm⟩ := h t ht
  have := off' hm i j hi hj
  simp [hij] at this

/-- The symmetry that exchanges the corners `1` and `2` of the base. -/
def s12 : Equiv.Perm (Fin 7) := ⟨![0, 2, 1, 3, 4, 6, 5], ![0, 2, 1, 3, 4, 6, 5], by decide, by decide⟩
/-- The symmetry that exchanges the corners `1` and `3` of the base. -/
def s13 : Equiv.Perm (Fin 7) := ⟨![0, 3, 2, 1, 5, 4, 6], ![0, 3, 2, 1, 5, 4, 6], by decide, by decide⟩
/-- The symmetry that exchanges the corners `2` and `3` of the base. -/
def s23 : Equiv.Perm (Fin 7) := ⟨![0, 1, 3, 2, 6, 5, 4], ![0, 1, 3, 2, 6, 5, 4], by decide, by decide⟩

theorem Solid.s12 {x : Fin 7 → ℝ³} (h : Solid x) : Solid (x ∘ s12) := h.comp _ (by decide +kernel)
theorem Solid.s13 {x : Fin 7 → ℝ³} (h : Solid x) : Solid (x ∘ s13) := h.comp _ (by decide +kernel)
theorem Solid.s23 {x : Fin 7 → ℝ³} (h : Solid x) : Solid (x ∘ s23) := h.comp _ (by decide +kernel)

/-! ### The pentagon -/

/-- Seen along a direction in the plane of `016`, on the segment, the face `014` is visible. -/
theorem visible014 {x : Fin 7 → ℝ³} {n016 n014 n123 n124 : ℝ³} (h016 : IsOuterNormal x {0, 1, 6} n016) (h014 : IsOuterNormal x {0, 1, 4} n014)
    (h123 : IsOuterNormal x {1, 2, 3} n123) (h124 : IsOuterNormal x {1, 2, 4} n124) (hx : x 2 - x 1 ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h0 : ⟪n016, s • (x 1 - x 3) + t • (x 2 - x 3)⟫ = 0) : 0 < ⟪n014, s • (x 1 - x 3) + t • (x 2 - x 3)⟫ := by
  have e : s • (x 1 - x 3) + t • (x 2 - x 3) = t • (x 2 - x 1) - (s + t) • (x 3 - x 1) := by module
  rw [e, inner_sub_right, inner_smul_right, inner_smul_right] at h0 ⊢
  have A2 := off h016 2 1
  have B2 := off h014 2 1
  set L := ⟪n016, x 2 - x 1⟫ • n014 - ⟪n014, x 2 - x 1⟫ • n016 with hL
  have hv : ∀ v, ⟪L, v⟫ = ⟪n016, x 2 - x 1⟫ * ⟪n014, v⟫ - ⟪n014, x 2 - x 1⟫ * ⟪n016, v⟫ := fun v => by
    rw [hL, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have g := gram n123 n124 L (x 0 - x 1) (x 3 - x 1) (x 4 - x 1)
  rw [det3_eq_zero hx (on h123 2 1) (on h124 2 1) (by rw [hv]; ring), on h123 3 1, on h124 4 1, hv, hv, hv, on h014 0 1, on h016 0 1, on h014 4 1] at g
  have C0 := off h123 0 1
  have C4 := off h123 4 1
  have D0 := off h124 0 1
  have D3 := off h124 3 1
  have A4 := off h016 4 1
  have L3 : 0 < ⟪n016, x 2 - x 1⟫ * ⟪n014, x 3 - x 1⟫ - ⟪n014, x 2 - x 1⟫ * ⟪n016, x 3 - x 1⟫ := by
    have h1 := mul_pos (mul_pos_of_neg_of_neg C0 D3) (mul_pos_of_neg_of_neg B2 A4)
    have h2 := mul_pos_of_neg_of_neg C4 D0
    by_contra h
    push Not at h
    linarith only [g, h1, mul_nonneg h2.le (neg_nonneg.2 h)]
  by_contra h
  push Not at h
  nlinarith only [hs, ht, h0, B2, L3, mul_nonneg_of_nonpos_of_nonpos A2.le h]

/-- **The pentagon.** Without a triangular shadow, the outline of some view is `1 2 5 0 6`. -/
theorem pentagon {x : Fin 7 → ℝ³} (h : Solid x) (hT : ¬ HasTriangularShadow (univ.image x)) :
    ∃ u : ℝ³, u ≠ 0 ∧ Side x u 1 2 ∧ Side x u 2 5 ∧ Side x u 5 0 ∧ Side x u 0 6 ∧ Side x u 6 1 := by
  have hx := h.injective
  obtain ⟨n014, h014⟩ := h {0, 1, 4} (by decide)
  obtain ⟨n016, h016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n024, h024⟩ := h {0, 2, 4} (by decide)
  obtain ⟨n025, h025⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n035, h035⟩ := h {0, 3, 5} (by decide)
  obtain ⟨n036, h036⟩ := h {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := h {1, 2, 4} (by decide)
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := h {2, 3, 5} (by decide)
  have ne : ∀ {m u : ℝ³}, 0 < ⟪m, u⟫ → u ≠ 0 := by rintro m u hu rfl; simp at hu
  have e : ∀ (m : ℝ³) (s t ε : ℝ), ⟪m, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ =
      s * ⟪m, x 1 - x 3⟫ + t * ⟪m, x 2 - x 3⟫ + ε * ⟪m, x 0 - x 3⟫ := fun m s t ε => by simp only [inner_add_right, inner_smul_right]
  have v124 : ∀ s t : ℝ, 0 < s → 0 < t → 0 < s * ⟪n124, x 1 - x 3⟫ + t * ⟪n124, x 2 - x 3⟫ := fun s t hs ht =>
    add_pos (mul_pos hs (off' h124 1 3)) (mul_pos ht (off' h124 2 3))
  have v123 : ∀ s t ε : ℝ, 0 < ε → ⟪n123, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := fun s t ε hε => by
    rw [e, on h123 1 3, on h123 2 3]; linarith [mul_neg_of_pos_of_neg hε (off h123 0 3)]
  rcases segment_cases (P1 := ⟪n016, x 2 - x 3⟫) (Q0 := ⟪n025, x 1 - x 3⟫) (off' h016 1 3) (off' h025 2 3) with ⟨s, t, hs, ht, hf, hg⟩ | ⟨nf1, ng0, hfg⟩
  · obtain ⟨ε, hε, ε0⟩ := ((eventually_pos ⟪n124, x 0 - x 3⟫ (v124 s t hs ht)).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    have a1 : 0 < ⟪n124, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by rw [e]; exact hε
    have a2 : 0 < ⟪n016, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by rw [e]; linarith [mul_pos ε0 (off' h016 0 3)]
    have a3 : 0 < ⟪n025, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by rw [e]; linarith [mul_pos ε0 (off' h025 0 3)]
    have b1 : ⟪n235, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by
      rw [e, on h235 2 3]; linarith [mul_neg_of_pos_of_neg ε0 (off h235 0 3), mul_neg_of_pos_of_neg hs (off h235 1 3)]
    have b2 : ⟪n136, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by
      rw [e, on h136 1 3]; linarith [mul_neg_of_pos_of_neg ε0 (off h136 0 3), mul_neg_of_pos_of_neg ht (off h136 2 3)]
    have b3 : ⟪n035, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by
      rw [e, on h035 0 3]; linarith [mul_neg_of_pos_of_neg hs (off h035 1 3), mul_neg_of_pos_of_neg ht (off h035 2 3)]
    have b4 : ⟪n036, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by
      rw [e, on h036 0 3]; linarith [mul_neg_of_pos_of_neg hs (off h036 1 3), mul_neg_of_pos_of_neg ht (off h036 2 3)]
    exact ⟨_, ne a1, side h124 h123 a1 (v123 s t ε ε0) 1 2, side h025 h235 a3 b1 2 5, side h025 h035 a3 b3 5 0, side h016 h036 a2 b4 0 6,
      side h016 h136 a2 b2 6 1⟩
  · exfalso
    have pf0 := off' h016 1 3
    have pg1 := off' h025 2 3
    -- the faces `014` and `024` at the two ends of the part of the segment where `016` and `025` are hidden
    have p := visible014 (x := x) h016 h014 h123 h124 (sub_ne_zero.2 (hx.ne (by decide))) (neg_pos.2 nf1) pf0
      (by simp only [inner_add_right, inner_smul_right]; ring)
    have q := visible014 (x := x ∘ s12) (n016 := n025) (n014 := n024) (n123 := n123) (n124 := n124) (outer_perm _ h025)
      (outer_perm _ h024) (outer_perm _ h123) (outer_perm _ h124)
      (sub_ne_zero.2 ((hx.comp s12.injective).ne (by decide))) (neg_pos.2 ng0) pg1
      (by change ⟪n025, _ • (x 2 - x 3) + _ • (x 1 - x 3)⟫ = 0; simp only [inner_add_right, inner_smul_right]; ring)
    change 0 < ⟪n024, _ • (x 2 - x 3) + _ • (x 1 - x 3)⟫ at q
    simp only [inner_add_right, inner_smul_right] at p q
    set f0 := ⟪n016, x 1 - x 3⟫
    set f1 := ⟪n016, x 2 - x 3⟫
    set g0 := ⟪n025, x 1 - x 3⟫
    set g1 := ⟪n025, x 2 - x 3⟫
    -- `α`, `β` are the coordinates between the two ends
    have F : ∀ α β : ℝ, 0 < α → 0 < β → 0 < -((α * -f1 + β * g1) * f0 + (α * f0 + β * -g0) * f1) :=
      fun α β _ hβ => by nlinarith only [hfg, hβ]
    have G : ∀ α β : ℝ, 0 < α → 0 < β → 0 < -((α * -f1 + β * g1) * g0 + (α * f0 + β * -g0) * g1) :=
      fun α β hα _ => by nlinarith only [hfg, hα]
    have S : ∀ α β : ℝ, 0 < α → 0 < β → 0 < α * -f1 + β * g1 := fun α β _ _ => by nlinarith
    have T : ∀ α β : ℝ, 0 < α → 0 < β → 0 < α * f0 + β * -g0 := fun α β _ _ => by nlinarith
    rcases segment_cases (P1 := g1 * ⟪n014, x 1 - x 3⟫ + -g0 * ⟪n014, x 2 - x 3⟫) (Q0 := -f1 * ⟪n024, x 1 - x 3⟫ + f0 * ⟪n024, x 2 - x 3⟫)
      p (by linarith : 0 < g1 * ⟪n024, x 1 - x 3⟫ + -g0 * ⟪n024, x 2 - x 3⟫) with ⟨α, β, hα, hβ, h1, h2⟩ | ⟨h1, h2, h3⟩
    · set s := α * -f1 + β * g1 with hs
      set t := α * f0 + β * -g0 with ht
      obtain ⟨ε, ⟨⟨k1, k2⟩, k3⟩, ε0⟩ := ((((eventually_pos ⟪n124, x 0 - x 3⟫ (v124 s t (S α β hα hβ) (T α β hα hβ))).and
        (eventually_pos (-⟪n016, x 0 - x 3⟫) (F α β hα hβ))).and (eventually_pos (-⟪n025, x 0 - x 3⟫) (G α β hα hβ))).and self_mem_nhdsWithin).exists
      replace ε0 : 0 < ε := ε0
      have a1 : 0 < ⟪n124, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by rw [e]; exact k1
      have a2 : ⟪n016, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by rw [e]; linarith
      have a3 : ⟪n025, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by rw [e]; linarith
      have a4 : 0 < ⟪n014, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by
        rw [e, hs, ht]; linarith [mul_pos ε0 (off' h014 0 3)]
      have a5 : 0 < ⟪n024, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by
        rw [e, hs, ht]; linarith [mul_pos ε0 (off' h024 0 3)]
      exact hT (triangular (ne a1) hx (by decide) (by decide) (by decide) (side h014 h016 a4 a2 0 1) (side h124 h123 a1 (v123 s t ε ε0) 1 2)
        (side h024 h025 a5 a3 2 0))
    · set P0 := -f1 * ⟪n014, x 1 - x 3⟫ + f0 * ⟪n014, x 2 - x 3⟫ with hP0
      set P1 := g1 * ⟪n014, x 1 - x 3⟫ + -g0 * ⟪n014, x 2 - x 3⟫ with hP1
      set Q0 := -f1 * ⟪n024, x 1 - x 3⟫ + f0 * ⟪n024, x 2 - x 3⟫ with hQ0
      set Q1 := g1 * ⟪n024, x 1 - x 3⟫ + -g0 * ⟪n024, x 2 - x 3⟫ with hQ1
      have q' : 0 < Q1 := by linarith
      have hα : 0 < -P1 + Q1 := by linarith
      have hβ : 0 < P0 + -Q0 := by linarith
      set s := (-P1 + Q1) * -f1 + (P0 + -Q0) * g1 with hs
      set t := (-P1 + Q1) * f0 + (P0 + -Q0) * -g0 with ht
      have p1 : 0 < -(s * ⟪n014, x 1 - x 3⟫ + t * ⟪n014, x 2 - x 3⟫) := by
        have : s * ⟪n014, x 1 - x 3⟫ + t * ⟪n014, x 2 - x 3⟫ = Q1 * P0 - Q0 * P1 := by
          rw [hs, ht]; linear_combination -(-P1 + Q1) * hP0 - (P0 + -Q0) * hP1
        linarith
      have q1 : 0 < -(s * ⟪n024, x 1 - x 3⟫ + t * ⟪n024, x 2 - x 3⟫) := by
        have : s * ⟪n024, x 1 - x 3⟫ + t * ⟪n024, x 2 - x 3⟫ = Q1 * P0 - Q0 * P1 := by
          rw [hs, ht]; linear_combination -(-P1 + Q1) * hQ0 - (P0 + -Q0) * hQ1
        linarith
      obtain ⟨ε, ⟨⟨k1, k2⟩, k3⟩, ε0⟩ := ((((eventually_pos ⟪n124, x 0 - x 3⟫ (v124 s t (S _ _ hα hβ) (T _ _ hα hβ))).and
        (eventually_pos (-⟪n014, x 0 - x 3⟫) p1)).and (eventually_pos (-⟪n024, x 0 - x 3⟫) q1)).and self_mem_nhdsWithin).exists
      replace ε0 : 0 < ε := ε0
      have a1 : 0 < ⟪n124, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ := by rw [e]; exact k1
      have a2 : ⟪n014, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by rw [e]; linarith
      have a3 : ⟪n024, s • (x 1 - x 3) + t • (x 2 - x 3) + ε • (x 0 - x 3)⟫ < 0 := by rw [e]; linarith
      exact hT (triangular (ne a1) hx (by decide) (by decide) (by decide) (side h124 h123 a1 (v123 s t ε ε0) 1 2) (side h124 h024 a1 a3 2 4)
        (side h124 h014 a1 a2 4 1))

/-! ### The hexagon -/

/-- `p` points from `0` into the base, and is parallel to the planes of `124`, `235` and `136`. -/
def Tie (x : Fin 7 → ℝ³) (p : ℝ³) : Prop :=
  (∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ p = r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)) ∧
    ∀ f ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x f m ∧ ⟪m, p⟫ = 0

/-- Without a triangular shadow, the outline of some view is `1 4 2 5 3 6`, or the planes of `124`, `235` and `136` are parallel to one line. -/
theorem hexagon_or_tie {x : Fin 7 → ℝ³} (h : Solid x) (hT : ¬ HasTriangularShadow (univ.image x)) :
    (∃ u : ℝ³, u ≠ 0 ∧ Side x u 1 4 ∧ Side x u 4 2 ∧ Side x u 2 5 ∧ Side x u 5 3 ∧ Side x u 3 6 ∧ Side x u 6 1) ∨ ∃ p, Tie x p := by
  have hx := h.injective
  obtain ⟨n014, h014⟩ := h {0, 1, 4} (by decide)
  obtain ⟨n016, h016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n024, h024⟩ := h {0, 2, 4} (by decide)
  obtain ⟨n025, h025⟩ := h {0, 2, 5} (by decide)
  obtain ⟨n035, h035⟩ := h {0, 3, 5} (by decide)
  obtain ⟨n036, h036⟩ := h {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := h {1, 2, 4} (by decide)
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := h {2, 3, 5} (by decide)
  have e : ∀ (m : ℝ³) (r s t : ℝ), ⟪m, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ =
      r * ⟪m, x 1 - x 0⟫ + s * ⟪m, x 2 - x 0⟫ + t * ⟪m, x 3 - x 0⟫ := fun m r s t => by simp only [inner_add_right, inner_smul_right]
  obtain ⟨r, s, t, hr, hs, ht, H⟩ := triangle_cases (-⟪n124, x 3 - x 0⟫) (-⟪n235, x 1 - x 0⟫) (-⟪n136, x 2 - x 0⟫) (off' h124 1 0) (off' h124 2 0)
    (off' h235 2 0) (off' h235 3 0) (off' h136 1 0) (off' h136 3 0)
  have b0 : 0 < ⟪n123, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ := by
    rw [e]; linarith [mul_pos hr (off' h123 1 0), mul_pos hs (off' h123 2 0), mul_pos ht (off' h123 3 0)]
  have hu : r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0) ≠ 0 := by intro h0; rw [h0] at b0; simp at b0
  rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have a1 : 0 < ⟪n124, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ := by rw [e]; linarith
    have a2 : 0 < ⟪n235, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ := by rw [e]; linarith
    have a3 : 0 < ⟪n136, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ := by rw [e]; linarith
    have b1 : ⟪n014, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h014 1 0]; linarith [mul_neg_of_pos_of_neg hs (off h014 2 0), mul_neg_of_pos_of_neg ht (off h014 3 0)]
    have b2 : ⟪n016, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h016 1 0]; linarith [mul_neg_of_pos_of_neg hs (off h016 2 0), mul_neg_of_pos_of_neg ht (off h016 3 0)]
    have b3 : ⟪n024, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h024 2 0]; linarith [mul_neg_of_pos_of_neg hr (off h024 1 0), mul_neg_of_pos_of_neg ht (off h024 3 0)]
    have b4 : ⟪n025, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h025 2 0]; linarith [mul_neg_of_pos_of_neg hr (off h025 1 0), mul_neg_of_pos_of_neg ht (off h025 3 0)]
    have b5 : ⟪n035, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h035 3 0]; linarith [mul_neg_of_pos_of_neg hr (off h035 1 0), mul_neg_of_pos_of_neg hs (off h035 2 0)]
    have b6 : ⟪n036, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by
      rw [e, on h036 3 0]; linarith [mul_neg_of_pos_of_neg hr (off h036 1 0), mul_neg_of_pos_of_neg hs (off h036 2 0)]
    exact Or.inl ⟨_, hu, side h124 h014 a1 b1 1 4, side h124 h024 a1 b3 4 2, side h235 h025 a2 b4 2 5, side h235 h035 a2 b5 5 3,
      side h136 h036 a3 b6 3 6, side h136 h016 a3 b2 6 1⟩
  · have a1 : ⟪n124, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by rw [e]; linarith
    have a2 : ⟪n235, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by rw [e]; linarith
    have a3 : ⟪n136, r • (x 1 - x 0) + s • (x 2 - x 0) + t • (x 3 - x 0)⟫ < 0 := by rw [e]; linarith
    exact absurd (triangular hu hx (by decide) (by decide) (by decide) (side h123 h124 b0 a1 1 2) (side h123 h235 b0 a2 2 3) (side h123 h136 b0 a3 3 1)) hT
  · refine Or.inr ⟨_, ⟨r, s, t, hr, hs, ht, rfl⟩, fun f hf => ?_⟩
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨n124, h124, by rw [e]; linarith⟩
    · exact ⟨n235, h235, by rw [e]; linarith⟩
    · exact ⟨n136, h136, by rw [e]; linarith⟩

/-- A cap is not above both ends of its side of the base. -/
theorem cap_lt {x : Fin 7 → ℝ³} {p n016 n123 n136 : ℝ³} (h016 : IsOuterNormal x {0, 1, 6} n016) (h123 : IsOuterNormal x {1, 2, 3} n123)
    (h136 : IsOuterNormal x {1, 3, 6} n136) (p016 : ⟪n016, p⟫ < 0) (p123 : 0 < ⟪n123, p⟫) (p136 : ⟪n136, p⟫ = 0)
    (h31 : ⟪p, x 3 - x 1⟫ ≤ 0) : ⟪p, x 6 - x 1⟫ < 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at p123
  have hn : n136 ≠ 0 := by rintro rfl; simpa using off h136 0 1
  have g := gram p n123 n016 p (x 3 - x 1) (x 6 - x 1)
  rw [det3_eq_zero (F := p) (G := x 3 - x 1) (H := x 6 - x 1) hn (by rw [real_inner_comm]; exact p136) (by rw [real_inner_comm]; exact on h136 3 1)
    (by rw [real_inner_comm]; exact on h136 6 1), on h123 3 1, on h016 6 1] at g
  have pp := real_inner_self_pos.2 hp
  have C6 := off h123 6 1
  have A3 := off h016 3 1
  by_contra h
  push Not at h
  linarith only [g, mul_pos pp (mul_pos_of_neg_of_neg C6 A3), mul_nonneg (neg_nonneg.2 h31) (mul_pos_of_neg_of_neg C6 p016).le,
    mul_nonneg h (mul_pos p123 (neg_pos.2 A3)).le]

/-- The orientation of an edge between two faces. -/
theorem orient {x : Fin 7 → ℝ³} {t t' : Finset (Fin 7)} {F G : ℝ³} (h : IsOuterNormal x t F) (h' : IsOuterNormal x t' G) (a b c d : Fin 7)
    (hd : det3 (x b - x a) (x c - x a) (x d - x a) < 0) (hx : x b - x a ≠ 0)
    (ht : a ∈ t ∧ b ∈ t ∧ c ∈ t ∧ d ∉ t ∧ a ∈ t' ∧ b ∈ t' ∧ d ∈ t' ∧ c ∉ t' := by decide) :
    0 < MinimalityExtra.det3 F G (x b - x a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
  have g := gram F G (x b - x a) (x b - x a) (x c - x a) (x d - x a)
  rw [on h b a h2 h1, on h c a h3 h1, on h' b a h6 h5, on h' d a h7 h5] at g
  have k := mul_pos (real_inner_self_pos.2 hx) (mul_pos_of_neg_of_neg (off h d a h4 h1) (off h' c a h8 h5))
  have k' : 0 < det3 F G (x b - x a) := by
    by_contra hn
    push Not at hn
    linarith only [g, k, mul_nonneg_of_nonpos_of_nonpos hn hd.le]
  refine lt_of_lt_of_eq k' ?_
  simp only [MinimalityExtra.det3, det3_expand]

theorem zmod4 {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- The outline `1 6 3 2` is unimodal if `2` is above `1` or `3` and `6` is below `1` or `3`. -/
theorem ear {x : Fin 7 → ℝ³} (h : Solid x) (hd : det3 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1) < 0) {u n016 n036 n123 n124 n136 n235 : ℝ³}
    (h016 : IsOuterNormal x {0, 1, 6} n016) (h036 : IsOuterNormal x {0, 3, 6} n036) (h123 : IsOuterNormal x {1, 2, 3} n123)
    (h124 : IsOuterNormal x {1, 2, 4} n124) (h136 : IsOuterNormal x {1, 3, 6} n136) (h235 : IsOuterNormal x {2, 3, 5} n235)
    (u016 : ⟪n016, u⟫ < 0) (u036 : ⟪n036, u⟫ < 0) (u123 : 0 < ⟪n123, u⟫) (u124 : ⟪n124, u⟫ < 0) (u136 : 0 < ⟪n136, u⟫) (u235 : ⟪n235, u⟫ < 0)
    (h2 : ⟪x 1, u⟫ < ⟪x 2, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 2, u⟫) (h6 : ⟪x 6, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 3, u⟫) : IsLocallyRupert (univ.image x) := by
  have hx := h.injective
  have ne : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 := fun i j hij => sub_ne_zero.2 (hx.ne hij)
  have d6 := det_same (on h123 3 1) (on h123 2 1) (off h123 0 1) (off h123 6 1) hd
  have d4 := det_same (on h123 3 1) (on h123 2 1) (off h123 0 1) (off h123 4 1) hd
  have d5 := det_same (on h123 3 1) (on h123 2 1) (off h123 0 1) (off h123 5 1) hd
  have d0 := det_same (w := x 2 - x 1) (w' := x 0 - x 1) (on h136 6 1) (on h136 3 1) (off h136 2 1) (off h136 0 1)
    (by refine lt_of_eq_of_lt ?_ d6; simp only [det3_expand]; ring)
  have V : ∀ {t t' : Finset (Fin 7)} {F G : ℝ³}, IsOuterNormal x t F → IsOuterNormal x t' G → ∀ a b : Fin 7,
      (a ∈ t ∧ a ∈ t' ∧ ∀ j ∈ t, j ∈ t' → j = a ∨ j = b) → ∀ w ∈ univ.image x, ⟪F, w - x a⟫ ≤ 0 ∧ ⟪G, w - x a⟫ ≤ 0 ∧
        (⟪F, w - x a⟫ = 0 → ⟪G, w - x a⟫ = 0 → w = x a ∨ w = x b) := by
    intro t t' F G hF hG a b ⟨h1, h2, h3⟩ w hw
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    refine ⟨le hF j a h1, le hG j a h2, fun e1 e2 => ?_⟩
    have j1 : j ∈ t := by by_contra hj; exact (off hF j a hj h1).ne e1
    have j2 : j ∈ t' := by by_contra hj; exact (off hG j a hj h2).ne e2
    exact (h3 j j1 j2).imp (congrArg x) (congrArg x)
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  refine unimodalOutlineNextToViewLocally (univ.image x) u 0 4 (fun i => x ((![1, 6, 3, 2] : Fin 4 → Fin 7) i))
    (![n136, n136, n123, n123] : Fin 4 → ℝ³) (![n016, n036, n235, n124] : Fin 4 → ℝ³) (by rintro rfl; simp at u123) le_rfl
    (hx.comp (show Function.Injective (![1, 6, 3, 2] : Fin 4 → Fin 7) by decide)) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) ?_
  · exact ⟨mem 1, on h136 6 1, on h016 6 1, orient h136 h016 1 6 3 0 d0 (ne _ _ (by decide))⟩
  · exact ⟨mem 6, on h136 3 6, on h036 3 6, orient h136 h036 6 3 1 0 (by refine lt_of_eq_of_lt ?_ d0; simp only [det3_expand, PiLp.sub_apply]; ring) (ne _ _ (by decide))⟩
  · exact ⟨mem 3, on h123 2 3, on h235 2 3, orient h123 h235 3 2 1 5 (by refine lt_of_eq_of_lt ?_ d5; simp only [det3_expand, PiLp.sub_apply]; ring) (ne _ _ (by decide))⟩
  · exact ⟨mem 2, on h123 1 2, on h124 1 2, orient h123 h124 2 1 3 4 (by refine lt_of_eq_of_lt ?_ d4; simp only [det3_expand, PiLp.sub_apply]; ring) (ne _ _ (by decide))⟩
  · exact V h136 h016 1 6 (by decide)
  · exact V h136 h036 6 3 (by decide)
  · exact V h123 h235 3 2 (by decide)
  · exact V h123 h124 2 1 (by decide)
  · exact Or.inl u136
  · exact Or.inl u136
  · exact Or.inl u123
  · exact Or.inl u123
  · exact Or.inl u016
  · exact Or.inl u036
  · exact Or.inl u235
  · exact Or.inl u124
  · have c1 : ⟪x 2, u⟫ ≤ ⟪x 1, u⟫ → ⟪x 2, u⟫ ≤ ⟪x 3, u⟫ → False := fun a b => by rcases h2 with h | h <;> linarith
    have c2 : ⟪x 1, u⟫ ≤ ⟪x 6, u⟫ → ⟪x 3, u⟫ ≤ ⟪x 6, u⟫ → False := fun a b => by rcases h6 with h | h <;> linarith
    refine zmod4 (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_) (zmod4 ?_ ?_ ?_ ?_)
    · exact fun a => absurd rfl a
    · exact fun _ a => absurd rfl a
    · exact fun _ _ _ a _ _ b => c1 a b
    · exact fun _ _ a => absurd rfl a
    · exact fun _ _ a => absurd rfl a
    · exact fun a => absurd rfl a
    · exact fun _ a => absurd rfl a
    · exact fun _ _ _ a b _ _ => c2 a b
    · exact fun _ _ _ _ a b _ => c1 b a
    · exact fun _ _ a => absurd rfl a
    · exact fun a => absurd rfl a
    · exact fun _ a => absurd rfl a
    · exact fun _ a => absurd rfl a
    · exact fun _ _ _ _ _ a b => c2 a b
    · exact fun _ _ a => absurd rfl a
    · exact fun a => absurd rfl a

/-! ### The three planes parallel to one line -/

theorem base_det {x : Fin 7 → ℝ³} (h : Solid x) : det3 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1) ≠ 0 := by
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := h {1, 2, 4} (by decide)
  obtain ⟨n136, h136⟩ := h {1, 3, 6} (by decide)
  intro h0
  have g := gram n123 n124 n136 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1)
  rw [h0, on h123 3 1, on h123 2 1, on h124 2 1, on h136 3 1] at g
  have := mul_neg_of_neg_of_pos (off h123 0 1) (mul_pos_of_neg_of_neg (off h124 3 1) (off h136 2 1))
  linarith

theorem Tie.comp {x : Fin 7 → ℝ³} {p : ℝ³} (h : Tie x p) :
    Tie (x ∘ s12) p ∧ Tie (x ∘ s13) p ∧ Tie (x ∘ s23) p := by
  obtain ⟨⟨r, s, t, hr, hs, ht, e⟩, H⟩ := h
  obtain ⟨n124, h124, p124⟩ := H {1, 2, 4} (by decide)
  obtain ⟨n235, h235, p235⟩ := H {2, 3, 5} (by decide)
  obtain ⟨n136, h136, p136⟩ := H {1, 3, 6} (by decide)
  refine ⟨⟨⟨s, r, t, hs, hr, ht, ?_⟩, fun f hf => ?_⟩, ⟨⟨t, s, r, ht, hs, hr, ?_⟩, fun f hf => ?_⟩, ⟨⟨r, t, s, hr, ht, hs, ?_⟩, fun f hf => ?_⟩⟩
  · change p = s • (x 2 - x 0) + r • (x 1 - x 0) + t • (x 3 - x 0); rw [e]; module
  · simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, outer_perm s12 h124, p124⟩
    · exact ⟨_, outer_perm s12 h136, p136⟩
    · exact ⟨_, outer_perm s12 h235, p235⟩
  · change p = t • (x 3 - x 0) + s • (x 2 - x 0) + r • (x 1 - x 0); rw [e]; module
  · simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, outer_perm s13 h235, p235⟩
    · exact ⟨_, outer_perm s13 h124, p124⟩
    · exact ⟨_, outer_perm s13 h136, p136⟩
  · change p = r • (x 1 - x 0) + t • (x 3 - x 0) + s • (x 2 - x 0); rw [e]; module
  · simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, outer_perm s23 h136, p136⟩
    · exact ⟨_, outer_perm s23 h235, p235⟩
    · exact ⟨_, outer_perm s23 h124, p124⟩

/-- Tilt the view `p` a little, so that `136` becomes visible, and `124` and `235` hidden. -/
theorem ear_tie_aux {x : Fin 7 → ℝ³} (h : Solid x) {p : ℝ³} (hp : Tie x p) (hd : det3 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1) < 0) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h2 : 0 < ⟪p, x 2 - x 1⟫ ∨ 0 < ⟪p, x 2 - x 3⟫ ∨
      ⟪p, x 2 - x 1⟫ = 0 ∧ 0 < ⟪α • (x 1 - x 2) + β • (x 3 - x 2), x 2 - x 1⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨n016, h016⟩ := h {0, 1, 6} (by decide)
  obtain ⟨n036, h036⟩ := h {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := h {1, 2, 3} (by decide)
  obtain ⟨⟨r, s, t, hr, hs, ht, e⟩, H⟩ := hp
  obtain ⟨n124, h124, p124⟩ := H {1, 2, 4} (by decide)
  obtain ⟨n235, h235, p235⟩ := H {2, 3, 5} (by decide)
  obtain ⟨n136, h136, p136⟩ := H {1, 3, 6} (by decide)
  have e' : ∀ m : ℝ³, ⟪m, p⟫ = r * ⟪m, x 1 - x 0⟫ + s * ⟪m, x 2 - x 0⟫ + t * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [e]; simp only [inner_add_right, inner_smul_right]
  have p123 : 0 < ⟪n123, p⟫ := by
    rw [e']; linarith only [mul_pos hr (off' h123 1 0), mul_pos hs (off' h123 2 0), mul_pos ht (off' h123 3 0)]
  have p016 : ⟪n016, p⟫ < 0 := by
    rw [e', on h016 1 0]; linarith [mul_neg_of_pos_of_neg hs (off h016 2 0), mul_neg_of_pos_of_neg ht (off h016 3 0)]
  have p036 : ⟪n036, p⟫ < 0 := by
    rw [e', on h036 3 0]; linarith [mul_neg_of_pos_of_neg hr (off h036 1 0), mul_neg_of_pos_of_neg hs (off h036 2 0)]
  have p6 : 0 < ⟪p, x 1 - x 6⟫ ∨ 0 < ⟪p, x 3 - x 6⟫ := by
    rcases le_total ⟪p, x 3 - x 1⟫ 0 with h31 | h31
    · have := cap_lt h016 h123 h136 p016 p123 p136 h31
      left; simp only [inner_sub_right] at this ⊢; linarith
    · have := cap_lt (x := x ∘ s13) (p := p) (outer_perm s13 h036) (outer_perm s13 h123) (outer_perm s13 h136) p036 p123 p136
        (by change ⟪p, x 1 - x 3⟫ ≤ 0; simp only [inner_sub_right] at h31 ⊢; linarith)
      change ⟪p, x 6 - x 3⟫ < 0 at this
      right; simp only [inner_sub_right] at this ⊢; linarith
  set d := α • (x 1 - x 2) + β • (x 3 - x 2) with hdd
  have ed : ∀ m : ℝ³, ⟪m, d⟫ = α * ⟪m, x 1 - x 2⟫ + β * ⟪m, x 3 - x 2⟫ := fun m => by simp only [hdd, inner_add_right, inner_smul_right]
  have d124 : ⟪n124, d⟫ < 0 := by rw [ed, on h124 1 2]; linarith [mul_neg_of_pos_of_neg hβ (off h124 3 2)]
  have d235 : ⟪n235, d⟫ < 0 := by rw [ed, on h235 3 2]; linarith [mul_neg_of_pos_of_neg hα (off h235 1 2)]
  have d136 : 0 < ⟪n136, d⟫ := by rw [ed]; linarith [mul_pos hα (off' h136 1 2), mul_pos hβ (off' h136 3 2)]
  have low : ∀ i j : Fin 7, 0 < ⟪p, x i - x j⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪p, x i - x j⟫ + ε * ⟪d, x i - x j⟫ := fun i j hij => eventually_pos _ hij
  have E2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪p, x 2 - x 1⟫ + ε * ⟪d, x 2 - x 1⟫ ∨ 0 < ⟪p, x 2 - x 3⟫ + ε * ⟪d, x 2 - x 3⟫ := by
    rcases h2 with h2 | h2 | ⟨h2, h3⟩
    · exact (low _ _ h2).mono fun _ => Or.inl
    · exact (low _ _ h2).mono fun _ => Or.inr
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Or.inl (by rw [h2, zero_add]; exact mul_pos hε h3)
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪p, x 1 - x 6⟫ + ε * ⟪d, x 1 - x 6⟫ ∨ 0 < ⟪p, x 3 - x 6⟫ + ε * ⟪d, x 3 - x 6⟫ := by
    rcases p6 with h2 | h2
    · exact (low _ _ h2).mono fun _ => Or.inl
    · exact (low _ _ h2).mono fun _ => Or.inr
  obtain ⟨ε, ⟨⟨⟨⟨k2, k6⟩, k123⟩, k016⟩, k036⟩, ε0⟩ := (((((E2.and E6).and (eventually_pos ⟪n123, d⟫ p123)).and
    (eventually_pos (-⟪n016, d⟫) (neg_pos.2 p016))).and (eventually_pos (-⟪n036, d⟫) (neg_pos.2 p036))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have ev : ∀ m : ℝ³, ⟪m, p + ε • d⟫ = ⟪m, p⟫ + ε * ⟪m, d⟫ := fun m => by rw [inner_add_right, inner_smul_right]
  have cm : ∀ i j : Fin 7, 0 < ⟪p, x i - x j⟫ + ε * ⟪d, x i - x j⟫ → ⟪x j, p + ε • d⟫ < ⟪x i, p + ε • d⟫ := fun i j hij => by
    rw [ev, ev, real_inner_comm p, real_inner_comm d, real_inner_comm p, real_inner_comm d]
    simp only [inner_sub_right] at hij
    linarith
  exact ear h hd h016 h036 h123 h124 h136 h235 (u := p + ε • d) (by rw [ev]; linarith) (by rw [ev]; linarith) (by rw [ev]; exact k123)
    (by rw [ev, p124]; linarith [mul_neg_of_pos_of_neg ε0 d124]) (by rw [ev, p136]; linarith [mul_pos ε0 d136])
    (by rw [ev, p235]; linarith [mul_neg_of_pos_of_neg ε0 d235]) (k2.imp (cm 2 1) (cm 2 3)) (k6.imp (cm 1 6) (cm 3 6))

/-- The corner `2` is not above `1` or `3`, and if all three are level, the angle at `2` is not obtuse. -/
theorem ear_tie {x : Fin 7 → ℝ³} (h : Solid x) {p : ℝ³} (hp : Tie x p) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪p, x 2 - x 1⟫ ≤ 0 ∧ ⟪p, x 2 - x 3⟫ ≤ 0 ∧ (⟪p, x 2 - x 1⟫ = 0 → ⟪p, x 2 - x 3⟫ = 0 → 0 ≤ ⟪x 1 - x 2, x 3 - x 2⟫) := by
  have key : ∀ y : Fin 7 → ℝ³, Solid y → Tie y p → det3 (y 3 - y 1) (y 2 - y 1) (y 0 - y 1) < 0 → ¬ IsLocallyRupert (univ.image y) →
      ⟪p, y 2 - y 1⟫ ≤ 0 ∧ ⟪p, y 2 - y 3⟫ ≤ 0 ∧ (⟪p, y 2 - y 1⟫ = 0 → 0 ≤ ⟪y 1 - y 2, y 3 - y 2⟫) := by
    intro y hy hp hd hL
    refine ⟨?_, ?_, fun h0 => ?_⟩ <;> by_contra hn <;> push Not at hn <;> refine hL ?_
    · exact ear_tie_aux hy hp hd one_pos one_pos (Or.inl hn)
    · exact ear_tie_aux hy hp hd one_pos one_pos (Or.inr (Or.inl hn))
    · have h1 : 0 < ⟪y 1 - y 2, y 1 - y 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hy.injective.ne (by decide)))
      refine ear_tie_aux hy hp hd (neg_pos.2 hn) (mul_pos two_pos h1) (Or.inr (Or.inr ⟨h0, ?_⟩))
      have e : ⟪(-⟪y 1 - y 2, y 3 - y 2⟫) • (y 1 - y 2) + (2 * ⟪y 1 - y 2, y 1 - y 2⟫) • (y 3 - y 2), y 2 - y 1⟫ =
          -(⟪y 1 - y 2, y 1 - y 2⟫ * ⟪y 1 - y 2, y 3 - y 2⟫) := by
        rw [← neg_sub (y 1) (y 2), inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (y 1 - y 2) (y 3 - y 2)]
        ring
      rw [e]; exact neg_pos.2 (mul_neg_of_pos_of_neg h1 hn)
  rcases lt_or_gt_of_ne (base_det h) with hd | hd
  · obtain ⟨h1, h2, h3⟩ := key x h hp hd hL
    exact ⟨h1, h2, fun a _ => h3 a⟩
  · obtain ⟨h1, h2, h3⟩ := key (x ∘ s13) h.s13 hp.comp.2.1
      (by change det3 (x 1 - x 3) (x 2 - x 3) (x 0 - x 3) < 0
          refine lt_of_eq_of_lt ?_ (neg_neg_of_pos hd); simp only [det3_expand, PiLp.sub_apply]; ring)
      (by rwa [← image_image, image_univ_equiv])
    exact ⟨h2, h1, fun _ b => by rw [real_inner_comm]; exact h3 b⟩

/-- The plane of a face at a cap `k` over the side `ab` of the base is unique. -/
theorem cap_normal {x : Fin 7 → ℝ³} {p F F' G H : ℝ³} (a b k : Fin 7) {t g h : Finset (Fin 7)} (hF : IsOuterNormal x t F) (hF' : IsOuterNormal x t F')
    (hG : IsOuterNormal x g G) (hH : IsOuterNormal x h H) (h0 : ⟪F, p⟫ = 0)
    (ht : a ∈ t ∧ b ∈ t ∧ k ∈ t ∧ 0 ∉ t ∧ a ∈ g ∧ b ∉ g ∧ k ∈ g ∧ 0 ∈ g ∧ a ∉ h ∧ b ∈ h ∧ k ∈ h ∧ 0 ∈ h := by decide) : ⟪F', p⟫ = 0 := by
  obtain ⟨a1, b1, k1, o1, a2, b2, k2, o2, a3, b3, k3, o3⟩ := ht
  have gr := gram F G H (x a - x k) (x b - x k) (x 0 - x k)
  rw [on hF a k a1 k1, on hF b k b1 k1, on hG a k a2 k2, on hH b k b3 k3] at gr
  have hD : det3 (x a - x k) (x b - x k) (x 0 - x k) ≠ 0 := by
    intro hD
    rw [hD] at gr
    linarith [mul_neg_of_neg_of_pos (off hF 0 k o1 k1) (mul_pos_of_neg_of_neg (off hG b k b2 k2) (off hH a k a3 k3))]
  have e : ∀ E : ℝ³, det3 (x a - x k) (x b - x k) (x 0 - x k) * ⟪E, p⟫ = ⟪E, x a - x k⟫ * det3 p (x b - x k) (x 0 - x k) +
      ⟪E, x b - x k⟫ * det3 (x a - x k) p (x 0 - x k) + ⟪E, x 0 - x k⟫ * det3 (x a - x k) (x b - x k) p := fun E => by
    simp only [det3_expand, inner3]; ring
  have e1 := e F
  have e2 := e F'
  rw [on hF a k a1 k1, on hF b k b1 k1, h0] at e1
  rw [on hF' a k a1 k1, on hF' b k b1 k1] at e2
  have : det3 (x a - x k) (x b - x k) p = 0 := by
    have : ⟪F, x 0 - x k⟫ * det3 (x a - x k) (x b - x k) p = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (off hF 0 k o1 k1).ne
  rw [this] at e2
  exact (mul_eq_zero.1 (by linarith : det3 (x a - x k) (x b - x k) (x 0 - x k) * ⟪F', p⟫ = 0)).resolve_left hD

/-- **The hexagon.** If the solid is not locally Rupert, the outline of some view is `1 4 2 5 3 6`, or the faces `124`, `235`, `136` are
perpendicular to the base, which has no obtuse angle. -/
theorem hexagon {x : Fin 7 → ℝ³} (h : Solid x) (hL : ¬ IsLocallyRupert (univ.image x)) :
    (∃ u : ℝ³, u ≠ 0 ∧ Side x u 1 4 ∧ Side x u 4 2 ∧ Side x u 2 5 ∧ Side x u 5 3 ∧ Side x u 3 6 ∧ Side x u 6 1) ∨
      (∀ f ∈ ({{1, 2, 4}, {2, 3, 5}, {1, 3, 6}} : Finset (Finset (Fin 7))), ∀ m m', IsOuterNormal x {1, 2, 3} m → IsOuterNormal x f m' → ⟪m, m'⟫ = 0) ∧
      0 ≤ ⟪x 2 - x 1, x 3 - x 1⟫ ∧ 0 ≤ ⟪x 1 - x 2, x 3 - x 2⟫ ∧ 0 ≤ ⟪x 1 - x 3, x 2 - x 3⟫ := by
  refine (hexagon_or_tie h fun hT => hL (triangularShadowLocally _ hT)).imp_right ?_
  rintro ⟨p, hp⟩
  have im : ∀ π : Equiv.Perm (Fin 7), ¬ IsLocallyRupert (univ.image (x ∘ π)) := fun π => by rwa [← image_image, image_univ_equiv]
  obtain ⟨a1, a2, a3⟩ := ear_tie h hp hL
  obtain ⟨b1, b2, b3⟩ := ear_tie h.s12 hp.comp.1 (im s12)
  obtain ⟨c1, c2, c3⟩ := ear_tie h.s23 hp.comp.2.2 (im TricappedViews.s23)
  change ⟪p, x 1 - x 2⟫ ≤ 0 at b1
  change ⟪p, x 1 - x 3⟫ ≤ 0 at b2
  change ⟪p, x 1 - x 2⟫ = 0 → ⟪p, x 1 - x 3⟫ = 0 → 0 ≤ ⟪x 2 - x 1, x 3 - x 1⟫ at b3
  change ⟪p, x 3 - x 1⟫ ≤ 0 at c1
  change ⟪p, x 3 - x 2⟫ ≤ 0 at c2
  change ⟪p, x 3 - x 1⟫ = 0 → ⟪p, x 3 - x 2⟫ = 0 → 0 ≤ ⟪x 1 - x 3, x 2 - x 3⟫ at c3
  have l21 : ⟪p, x 2 - x 1⟫ = 0 := by simp only [inner_sub_right] at *; linarith
  have l31 : ⟪p, x 3 - x 1⟫ = 0 := by simp only [inner_sub_right] at *; linarith
  have l : ⟪p, x 1 - x 2⟫ = 0 ∧ ⟪p, x 1 - x 3⟫ = 0 ∧ ⟪p, x 2 - x 3⟫ = 0 ∧ ⟪p, x 3 - x 2⟫ = 0 := by
    simp only [inner_sub_right] at l21 l31 ⊢; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨fun f hf m m' hm hm' => ?_, b3 l.1 l.2.1, a3 l21 l.2.2.1, c3 l31 l.2.2.2⟩
  have p' : ⟪m', p⟫ = 0 := by
    obtain ⟨n, hn, h0⟩ := hp.2 f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · obtain ⟨G, hG⟩ := h {0, 1, 4} (by decide)
      obtain ⟨H, hH⟩ := h {0, 2, 4} (by decide)
      exact cap_normal 1 2 4 hn hm' hG hH h0
    · obtain ⟨G, hG⟩ := h {0, 2, 5} (by decide)
      obtain ⟨H, hH⟩ := h {0, 3, 5} (by decide)
      exact cap_normal 2 3 5 hn hm' hG hH h0
    · obtain ⟨G, hG⟩ := h {0, 1, 6} (by decide)
      obtain ⟨H, hH⟩ := h {0, 3, 6} (by decide)
      exact cap_normal 1 3 6 hn hm' hG hH h0
  -- `m` is a multiple of `p`
  have hD := base_det h
  have pp : p ≠ 0 := by
    rintro rfl
    obtain ⟨⟨r, s, t, hr, hs, ht, e⟩, -⟩ := hp
    have e' := congrArg (fun v => ⟪m, v⟫) e
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at e'
    linarith [mul_pos hr (off' hm 1 0), mul_pos hs (off' hm 2 0), mul_pos ht (off' hm 3 0)]
  set v := ⟪p, p⟫ • m - ⟪p, m⟫ • p with hv
  have v0 : v = 0 := by
    by_contra hv0
    have ip : ∀ w, ⟪w, v⟫ = ⟪p, p⟫ * ⟪w, m⟫ - ⟪p, m⟫ * ⟪w, p⟫ := fun w => by rw [hv, inner_sub_right, inner_smul_right, inner_smul_right]
    have d0 := det3_eq_zero (F := x 3 - x 1) (G := x 2 - x 1) (H := p) hv0 (by rw [ip, real_inner_comm m, on hm 3 1, real_inner_comm p (x 3 - x 1), l31]; ring)
      (by rw [ip, real_inner_comm m, on hm 2 1, real_inner_comm p (x 2 - x 1), l21]; ring) (by rw [ip]; ring)
    have e : det3 (x 3 - x 1) (x 2 - x 1) (x 0 - x 1) * ⟪p, p⟫ = ⟪p, x 3 - x 1⟫ * det3 p (x 2 - x 1) (x 0 - x 1) +
        ⟪p, x 2 - x 1⟫ * det3 (x 3 - x 1) p (x 0 - x 1) + ⟪p, x 0 - x 1⟫ * det3 (x 3 - x 1) (x 2 - x 1) p := by
      simp only [det3_expand, inner3]; ring
    rw [l31, l21, d0] at e
    exact mul_ne_zero hD (real_inner_self_pos.2 pp).ne' (by linarith)
  have q : ⟪m', v⟫ = 0 := by rw [v0, inner_zero_right]
  rw [hv, inner_sub_right, inner_smul_right, inner_smul_right, p', mul_zero, sub_zero] at q
  rw [real_inner_comm]
  exact (mul_eq_zero.1 q).resolve_left (real_inner_self_pos.2 pp).ne'

/-! ### The statement -/

theorem outline5 {x : Fin 7 → ℝ³} {u : ℝ³} {a b c d e : Fin 7} (hu : u ≠ 0) (h1 : Side x u a b) (h2 : Side x u b c) (h3 : Side x u c d)
    (h4 : Side x u d e) (h5 : Side x u e a) : HasOutline x u ![a, b, c, d, e] := by
  refine ⟨hu, fun i => ?_⟩
  fin_cases i
  exacts [h1, h2, h3, h4, h5]

theorem outline6 {x : Fin 7 → ℝ³} {u : ℝ³} {a b c d e f : Fin 7} (hu : u ≠ 0) (h1 : Side x u a b) (h2 : Side x u b c) (h3 : Side x u c d)
    (h4 : Side x u d e) (h5 : Side x u e f) (h6 : Side x u f a) : HasOutline x u ![a, b, c, d, e, f] := by
  refine ⟨hu, fun i => ?_⟩
  fin_cases i
  exacts [h1, h2, h3, h4, h5, h6]

theorem Side.pull {x : Fin 7 → ℝ³} {u : ℝ³} {π : Equiv.Perm (Fin 7)} {a b a' b' : Fin 7} (h : Side (x ∘ π) u a b)
    (e : π a = a' ∧ π b = b' := by decide +kernel) : Side x u a' b' := by
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨m, h1, h2, h3⟩ := h
  refine ⟨m, h1, h2, fun j ja jb => ?_⟩
  simpa using h3 (π.symm j) (fun e => ja (by simp [← e])) (fun e => jb (by simp [← e]))

theorem Solid.pentagons {x : Fin 7 → ℝ³} (h : Solid x) (hT : ¬ HasTriangularShadow (univ.image x)) :
    (∃ u, HasOutline x u ![2, 3, 6, 0, 4]) ∧ (∃ u, HasOutline x u ![1, 3, 5, 0, 4]) ∧ ∃ u, HasOutline x u ![1, 2, 5, 0, 6] := by
  have im : ∀ π : Equiv.Perm (Fin 7), ¬ HasTriangularShadow (univ.image (x ∘ π)) := fun π => by rwa [← image_image, image_univ_equiv]
  obtain ⟨u, hu, h1, h2, h3, h4, h5⟩ := pentagon h.s13 (im TricappedViews.s13)
  obtain ⟨v, hv, k1, k2, k3, k4, k5⟩ := pentagon h.s23 (im TricappedViews.s23)
  obtain ⟨w, hw, l1, l2, l3, l4, l5⟩ := pentagon h hT
  exact ⟨⟨u, outline5 hu h1.symm.pull h5.symm.pull h4.symm.pull h3.symm.pull h2.symm.pull⟩,
    ⟨v, outline5 hv k1.pull k2.pull k3.pull k4.pull k5.pull⟩, w, outline5 hw l1 l2 l3 l4 l5⟩

/-- Proof of `OutlinesOfTricappedNoperts`. -/
theorem _root_.MinimalityExtra.outlinesOfTricappedNoperts : OutlinesOfTricappedNoperts := by
  intro x h hL
  replace h : Solid x := h
  obtain ⟨p1, p2, p3⟩ := h.pentagons fun hT => hL (triangularShadowLocally _ hT)
  have ang : ∀ a b c : ℝ³, 0 ≤ ⟪a - b, c - b⟫ → EuclideanGeometry.angle a b c ≤ Real.pi / 2 := fun a b c h0 =>
    Real.arccos_le_pi_div_two.2 (div_nonneg h0 (by positivity))
  refine ⟨p1, p2, p3, (hexagon h hL).imp ?_ fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ang _ _ _ h2, ang _ _ _ h3, ang _ _ _ h4⟩⟩
  rintro ⟨u, hu, h1, h2, h3, h4, h5, h6⟩
  exact ⟨u, outline6 hu h1 h2 h3 h4 h5 h6⟩

end Minimality.TricappedViews
