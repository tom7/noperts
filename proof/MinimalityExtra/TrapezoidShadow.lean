module

public import MinimalityExtra.KiteShadow
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# Shadows with a mirror line, first-order passages

Proofs of `TrapezoidShadowIsRupert`, `FourVerticesWithATrapezoidShadowIsRupert` and `ShadowWithAMirrorLineAndEndsIsRupert`.

- `Cone`: The condition for one corner. The inner point starts at the corner, and its velocity points to the inside of a triangle at this corner.
- `exists_passage`: If the condition is true at all corners, then a short motion is a passage. With the coordinates `X`, `Y` on the screen and the depth `D`, the outer picture is `(X + s D, s r X + Y - r D)`, and the inner one is `(-X + s D, s r X + Y + r D + δ)`. The products of the rows are equal, for all `s` and `r`.
- `isRupert_of_cones`: The same for vectors. The solid can be flat.
- `exists_trapezoid`, `exists_ends`: Explicit velocities for the two theorems.
- `ex_isRupert`, `ex2_isRupert`: Examples with 7 vertices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Matrix

namespace MinimalityExtra.TrapezoidShadow

open SlideCore (area)
open ContactSlide (mem_interior_of_path isRupert_of_frames)
open KiteShadow (eventually_inside flip_flip flip_continuous symmetric_inside pic pic_inside exists_unit inner_cross area_frame)

/-! ### The passage, in coordinates -/

/-- The mirror image of the point `i` is the point `j`, and `j`, `b`, `c` is a triangle. The inner point has the velocity `(l (D i - D j), r (D i + D j) + δ)` relative to the corner `j`, and this points strictly to the inside of the triangle. -/
def Cone {ι : Type*} (X Y D : ι → ℝ) (l r δ : ℝ) (i : ι) : Prop :=
  ∃ j b c, X j = -X i ∧ Y j = Y i ∧ 0 < (X b - X j) * (Y c - Y j) - (Y b - Y j) * (X c - X j) ∧
    0 < (X b - X j) * (r * (D i + D j) + δ) - (Y b - Y j) * (l * (D i - D j)) ∧
    0 < (X j - X c) * (r * (D i + D j) + δ) - (Y j - Y c) * (l * (D i - D j))

theorem continuous_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun s => ![f s, g s] := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simpa

theorem eventually_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- If all velocities point to the inside, then there is a passage. -/
theorem exists_passage {ι : Type*} [Finite ι] {X Y D : ι → ℝ} {l r δ : ℝ} (h : ∀ i, ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) ∨ Cone X Y D l r δ i) :
    ∃ t : ℝ, ∀ i, ![-X i + t * l * D i, t * l * (t * r) * X i + Y i + t * r * D i + t * δ] ∈
      interior (convexHull ℝ (Set.range fun j => ![X j + t * l * D j, t * l * (t * r) * X j + Y j - t * r * D j])) := by
  refine (eventually_all.2 fun i => ?_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
  rcases h i with h | ⟨j, b, c, h1, h2, h3, h4, h5⟩
  · refine (eventually_inside (p := fun t => ![-X i + t * l * D i, t * l * (t * r) * X i + Y i + t * r * D i + t * δ])
      (v := fun t j => ![X j + t * l * D j, t * l * (t * r) * X j + Y j - t * r * D j]) (continuous_pair (by fun_prop) (by fun_prop)) (fun j => continuous_pair (by fun_prop) (by fun_prop)) ?_).filter_mono nhdsWithin_le_nhds
    simpa using h
  · have e1 := eventually_pos (f := fun t => (X b + t * l * D b - (X j + t * l * D j)) * (r * (D i + D j) + δ + t * l * r * (X i - X j)) -
      (t * l * (t * r) * X b + Y b - t * r * D b - (t * l * (t * r) * X j + Y j - t * r * D j)) * (l * (D i - D j))) (by fun_prop) (by simpa using h4)
    have e2 := eventually_pos (f := fun t => (X j + t * l * D j - (X c + t * l * D c)) * (r * (D i + D j) + δ + t * l * r * (X i - X j)) -
      (t * l * (t * r) * X j + Y j - t * r * D j - (t * l * (t * r) * X c + Y c - t * r * D c)) * (l * (D i - D j))) (by fun_prop) (by simpa using h5)
    have e3 := eventually_pos (f := fun t => (X c + t * l * D c - (X b + t * l * D b)) * (t * l * (t * r) * X i + Y i + t * r * D i + t * δ - (t * l * (t * r) * X b + Y b - t * r * D b)) -
      (t * l * (t * r) * X c + Y c - t * r * D c - (t * l * (t * r) * X b + Y b - t * r * D b)) * (-X i + t * l * D i - (X b + t * l * D b))) (by fun_prop)
      (by simp only [zero_mul, add_zero, zero_add, sub_zero]; rw [← h1, ← h2]; linarith)
    filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with t e1 e2 e3 (t0 : 0 < t)
    have e1 := mul_pos t0 e1
    have e2 := mul_pos t0 e2
    have Xi : X i = -X j := by linarith
    refine mem_interior_of_path (convex_convexHull ℝ _) (M := 2) (v := fun k => ![X (![j, b, c, j] k) + t * l * D (![j, b, c, j] k), t * l * (t * r) * X (![j, b, c, j] k) + Y (![j, b, c, j] k) - t * r * D (![j, b, c, j] k)])
      (fun k => subset_convexHull ℝ _ (Set.mem_range_self (![j, b, c, j] k))) rfl fun k => ?_
    fin_cases k
    · rw [Xi] at e1; simp [area]; rw [Xi, ← h2]; linarith
    · simp [area]; linarith
    · rw [Xi] at e2; simp [area]; rw [Xi, ← h2]; linarith

/-! ### Vectors -/

/-- The theorem for a frame of unit vectors and an origin `O` on the mirror line. The points inside are described on the screen, so the solid can also be flat. -/
theorem isRupert_of_cones {ι : Type*} [Fintype ι] {x : ι → ℝ³} {O u e n : ℝ³} (uu : ⟪u, u⟫ = 1) (ee : ⟪e, e⟫ = 1) (nn : ⟪n, n⟫ = 1) (eu : ⟪e, u⟫ = 0) (nu : ⟪n, u⟫ = 0) (ne : ⟪n, e⟫ = 0)
    (h : ∃ l r δ : ℝ, ∀ i, pic O n e (x i) ∈ interior (convexHull ℝ (Set.range fun j => pic O n e (x j))) ∨
      Cone (fun i => ⟪n, x i - O⟫) (fun i => ⟪e, x i - O⟫) (fun i => ⟪u, x i - O⟫) l r δ i) : IsRupert (univ.image x) := by
  obtain ⟨l, r, δ, h⟩ := h
  have h' : ∀ i, ![-⟪n, x i - O⟫, ⟪e, x i - O⟫] ∈ interior (convexHull ℝ (Set.range fun j => ![⟪n, x j - O⟫, ⟪e, x j - O⟫])) ∨
      Cone (fun i => ⟪n, x i - O⟫) (fun i => ⟪e, x i - O⟫) (fun i => ⟪u, x i - O⟫) l r δ i := by
    intro i
    rcases h i with h1 | h1
    · left
      have := symmetric_inside (f := KiteShadow.flip.toAffineMap) flip_continuous flip_flip (z := fun j => pic O n e (x j)) (fun i => ?_) h1
      · simpa [KiteShadow.flip, pic] using this
      · rcases h i with h1 | ⟨j, b, c, h1, h2, -⟩
        · exact .inl h1
        · refine .inr ⟨j, ?_⟩
          ext k; fin_cases k
          · simpa [KiteShadow.flip, pic] using h1
          · simpa [KiteShadow.flip, pic] using h2
    · exact .inr h1
  obtain ⟨t, ht⟩ := exists_passage h'
  have un : ⟪u, n⟫ = 0 := by rw [real_inner_comm]; exact nu
  have ue : ⟪u, e⟫ = 0 := by rw [real_inner_comm]; exact eu
  have en : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact ne
  have hf : ∀ i j, ⟪![n, e, u] i, ![n, e, u] j⟫ = if i = j then (1 : ℝ) else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> first | exact nn | exact ee | exact uu | exact ne | exact nu | exact en | exact eu | exact un | exact ue
  refine isRupert_of_frames hf hf (x₀ := O) (y₀ := O) (cin := fun i => ![⟪n, x i - O⟫, ⟪e, x i - O⟫, ⟪u, x i - O⟫]) (cout := fun i => ![⟪n, x i - O⟫, ⟪e, x i - O⟫, ⟪u, x i - O⟫]) ?_ ?_
    (P₁ := !![1, 0, t * l; t * l * (t * r), 1, -(t * r)]) (P₂ := !![-1, 0, t * l; t * l * (t * r), 1, t * r]) ?_ ![0, t * δ] ?_
  · intro i l; fin_cases l <;> rfl
  · intro i l; fin_cases l <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
  · intro i
    have e1 : (fun j => !![1, 0, t * l; t * l * (t * r), 1, -(t * r)] *ᵥ ![⟪n, x j - O⟫, ⟪e, x j - O⟫, ⟪u, x j - O⟫]) = fun j => ![⟪n, x j - O⟫ + t * l * ⟪u, x j - O⟫, t * l * (t * r) * ⟪n, x j - O⟫ + ⟪e, x j - O⟫ - t * r * ⟪u, x j - O⟫] := by
      funext j; ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have e2 : !![-1, 0, t * l; t * l * (t * r), 1, t * r] *ᵥ ![⟪n, x i - O⟫, ⟪e, x i - O⟫, ⟪u, x i - O⟫] + ![0, t * δ] = ![-⟪n, x i - O⟫ + t * l * ⟪u, x i - O⟫, t * l * (t * r) * ⟪n, x i - O⟫ + ⟪e, x i - O⟫ + t * r * ⟪u, x i - O⟫ + t * δ] := by
      ext k; fin_cases k <;> simp <;> ring
    rw [e1, e2]; exact ht i

/-! ### The trapezoid -/

/-- The velocities for a trapezoid with the corners `a`, `b` (right and left end of the long base) and `c`, `d` (right and left end of the short base). First choose the speed `l` of the turn about the mirror line, then the speed `ε` of the long base. The short base has the speed `-1`. -/
theorem exists_trapezoid {ι : Type*} {X Y D : ι → ℝ} {a b c d : ι} {p q h : ℝ} (q0 : 0 < q) (qp : q < p) (h0 : 0 < h) (Xa : X a = p) (Xb : X b = -p) (Xc : X c = q) (Xd : X d = -q)
    (Ya : Y a = 0) (Yb : Y b = 0) (Yc : Y c = h) (Yd : Y d = h) (h1 : D a ≠ D b) (h2 : D a + D b ≠ D c + D d) :
    ∃ l r δ : ℝ, Cone X Y D l r δ a ∧ Cone X Y D l r δ b ∧ Cone X Y D l r δ c ∧ Cone X Y D l r δ d := by
  have p0 : 0 < p := q0.trans qp
  have k0 : 0 < p - q := sub_pos.2 qp
  obtain ⟨l, l1, l2⟩ : ∃ l : ℝ, 0 < l * (D a - D b) ∧ h * (l * (D d - D c)) < p - q := by
    have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p - q - h * (t * (D a - D b) * (D d - D c)) := eventually_pos (by fun_prop) (by simpa using k0)
    obtain ⟨t, h3, h4⟩ := (e.and self_mem_nhdsWithin).exists
    refine ⟨t * (D a - D b), ?_, by linarith⟩
    rw [mul_assoc]
    exact mul_pos h4 (mul_self_pos.2 (sub_ne_zero.2 h1))
  obtain ⟨ε, ε0, ε1⟩ : ∃ ε : ℝ, 0 < ε ∧ (p - q) * ε < h * (l * (D a - D b)) := by
    have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h * (l * (D a - D b)) - (p - q) * t := eventually_pos (by fun_prop) (by simpa using mul_pos h0 l1)
    obtain ⟨t, h3, h4⟩ := (e.and self_mem_nhdsWithin).exists
    exact ⟨t, h4, by linarith⟩
  obtain ⟨r, δ, r1, r2⟩ : ∃ r δ : ℝ, r * (D a + D b) + δ = ε ∧ r * (D c + D d) + δ = -1 := by
    have : D c + D d - (D a + D b) ≠ 0 := sub_ne_zero.2 h2.symm
    refine ⟨-(1 + ε) / (D c + D d - (D a + D b)), ε - -(1 + ε) / (D c + D d - (D a + D b)) * (D a + D b), by ring, ?_⟩
    field_simp; ring
  have r1' : r * (D b + D a) + δ = ε := by rw [add_comm (D b)]; exact r1
  have r2' : r * (D d + D c) + δ = -1 := by rw [add_comm (D d)]; exact r2
  have m1 := mul_pos p0 ε0
  have m2 := mul_pos p0 h0
  have m3 := mul_pos q0 h0
  refine ⟨l, r, δ, ⟨b, a, d, ?_⟩, ⟨a, c, b, ?_⟩, ⟨d, b, c, ?_⟩, ⟨c, d, a, ?_⟩⟩
  · rw [r1, Xa, Xb, Xd, Ya, Yb, Yd]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> linarith
  · rw [r1', Xa, Xb, Xc, Ya, Yb, Yc]; refine ⟨by ring, rfl, ?_, ?_, ?_⟩ <;> linarith
  · rw [r2, Xb, Xc, Xd, Yb, Yc, Yd]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> linarith
  · rw [r2', Xa, Xc, Xd, Ya, Yc, Yd]; refine ⟨by ring, rfl, ?_, ?_, ?_⟩ <;> linarith

/-- The square of a determinant, for two perpendicular unit vectors. -/
theorem det3_sq {n u : ℝ³} (nn : ⟪n, n⟫ = 1) (uu : ⟪u, u⟫ = 1) (nu : ⟪n, u⟫ = 0) (a : ℝ³) : det3 a n u ^ 2 = ⟪a, a⟫ - ⟪a, u⟫ ^ 2 - ⟪n, a⟫ ^ 2 := by
  have : det3 a n u ^ 2 = ⟪a, a⟫ * (⟪n, n⟫ * ⟪u, u⟫ - ⟪n, u⟫ ^ 2) - ⟪n, a⟫ * (⟪n, a⟫ * ⟪u, u⟫ - ⟪n, u⟫ * ⟪a, u⟫) + ⟪a, u⟫ * (⟪n, a⟫ * ⟪n, u⟫ - ⟪n, n⟫ * ⟪a, u⟫) := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [this, nn, uu, nu]; ring

/-- The trapezoid, for a view of length 1. -/
theorem isRupert_of_trapezoid {m : ℕ} {x : Fin m → ℝ³} {u : ℝ³} {A B C D : Fin m} (uu : ⟪u, u⟫ = 1) (hi : Function.Injective ![A, B, C, D]) (ho : HasOutline x u ![A, B, C, D])
    (h1 : det3 (x B - x A) (x C - x D) u = 0) (h2 : ⟪x B - x A, x A + x B - (x C + x D)⟫ = ⟪x B - x A, u⟫ * ⟪x A + x B - (x C + x D), u⟫)
    (h3 : ⟪x C - x D, x C - x D⟫ - ⟪x C - x D, u⟫ ^ 2 < ⟪x B - x A, x B - x A⟫ - ⟪x B - x A, u⟫ ^ 2)
    (h4 : ⟪u, x A⟫ ≠ ⟪u, x B⟫) (h5 : ⟪u, x A + x B - (x C + x D)⟫ ≠ 0) : IsRupert (univ.image x) := by
  obtain ⟨σ, hσ⟩ := EdgeRow.exists_sign (by norm_num) hi ho
  have CA : C ≠ A := hi.ne (show (2 : Fin 4) ≠ 0 by decide)
  have CB : C ≠ B := hi.ne (show (2 : Fin 4) ≠ 1 by decide)
  have AC : A ≠ C := CA.symm
  have AD : A ≠ D := hi.ne (show (0 : Fin 4) ≠ 3 by decide)
  have a1 : 0 < σ * det3 (x B - x A) (x C - x A) u := hσ 0 C CA CB
  have a2 : 0 < σ * det3 (x D - x C) (x A - x C) u := hσ 2 A AC AD
  obtain ⟨P, hP⟩ : ∃ P, P = x B - x A := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x C - x D := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = x A + x B - (x C + x D) := ⟨_, rfl⟩
  rw [← hP, ← hQ] at h1 h3
  rw [← hP, ← hW] at h2
  rw [← hW] at h5
  -- the axis `n`
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪P, u⟫ := ⟨_, rfl⟩
  have v0 : P - g • u ≠ 0 := by
    intro h
    rw [← hP, sub_eq_zero.1 h] at a1
    have : det3 (g • u) (x C - x A) u = 0 := by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, mul_zero] at a1; exact lt_irrefl _ a1
  obtain ⟨b, b0, nn⟩ := exists_unit v0
  obtain ⟨n, hn⟩ : ∃ n, n = b • (P - g • u) := ⟨_, rfl⟩
  rw [← hn] at nn
  have nz : ∀ z, ⟪n, z⟫ = b * (⟪P, z⟫ - g * ⟪u, z⟫) := fun z => by rw [hn, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have nu : ⟪n, u⟫ = 0 := by rw [nz, uu, ← hg]; ring
  have nP : 0 < ⟪n, P⟫ := by
    have : b * ⟪n, P⟫ = 1 := by
      rw [← nn]; nth_rewrite 3 [hn]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, nu]; ring
    exact pos_of_mul_pos_right (this ▸ one_pos) b0.le
  have nW : ⟪n, W⟫ = 0 := by rw [nz, h2, ← hg, real_inner_comm W u]; ring
  have dn : ∀ z, det3 z n u = b * det3 z P u := fun z => by rw [hn]; simp only [det3, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have dP : det3 P n u = 0 := by rw [dn]; simp only [det3]; ring
  have dQ : det3 Q n u = 0 := by
    have : det3 Q P u = -det3 P Q u := by simp only [det3]; ring
    rw [dn, this, h1]; ring
  -- the axis `e`
  have s0 : σ ≠ 0 := by rintro rfl; simp at a1
  obtain ⟨τ, τ1, τ2⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ 0 < τ * σ := by
    rcases lt_or_gt_of_ne s0 with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have pos : ∀ {S : ℝ}, 0 < σ * S → 0 < τ * S := fun {S} h => by
    have := mul_pos τ2 h
    have e : τ * σ * (σ * S) = σ ^ 2 * (τ * S) := by ring
    rw [e] at this
    exact pos_of_mul_pos_right this (sq_nonneg σ)
  obtain ⟨e, he⟩ : ∃ e, e = (-τ) • cross n u := ⟨_, rfl⟩
  have ez : ∀ z, ⟪e, z⟫ = -τ * det3 z n u := fun z => by rw [he, real_inner_smul_left, inner_cross]
  have eu : ⟪e, u⟫ = 0 := by rw [ez]; simp only [det3]; ring
  have ne : ⟪n, e⟫ = 0 := by rw [real_inner_comm, ez]; simp only [det3]; ring
  have ee : ⟪e, e⟫ = 1 := by rw [he, real_inner_smul_left, real_inner_smul_right, AnglesOfABipyramid.cross_inner, nn, uu, nu]; linarith
  have eP : ⟪e, P⟫ = 0 := by rw [ez, dP, mul_zero]
  have eQ : ⟪e, Q⟫ = 0 := by rw [ez, dQ, mul_zero]
  have fr : ∀ p q : ℝ³, ⟪n, p⟫ * ⟪e, q⟫ - ⟪e, p⟫ * ⟪n, q⟫ = τ * det3 p q u := fun p q => by
    have := area_frame nu nn p q
    rw [he, real_inner_smul_left, real_inner_smul_left]; linear_combination τ * this
  -- the corners on the screen
  obtain ⟨O, hO⟩ : ∃ O, O = (1 / 2 : ℝ) • (x A + x B) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪n, P⟫ / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪n, Q⟫ / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = -⟪e, W⟫ / 2 := ⟨_, rfl⟩
  have oA : x A - O = (-1 / 2 : ℝ) • P := by rw [hO, hP]; module
  have oB : x B - O = (1 / 2 : ℝ) • P := by rw [hO, hP]; module
  have oC : x C - O = (1 / 2 : ℝ) • Q - (1 / 2 : ℝ) • W := by rw [hO, hQ, hW]; module
  have oD : x D - O = (-1 / 2 : ℝ) • Q - (1 / 2 : ℝ) • W := by rw [hO, hQ, hW]; module
  have b1 : 0 < p * h := by
    have := pos a1
    have e1 : x C - x A = (1 / 2 : ℝ) • Q - (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • P := by rw [hP, hQ, hW]; module
    rw [← hP, ← fr, e1, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, eP, eQ] at this
    rw [hp, hh]; linarith
  have b2 : 0 < q * h := by
    have := pos a2
    have e1 : x A - x C = (-1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • W - (1 / 2 : ℝ) • P := by rw [hP, hQ, hW]; module
    have e2 : x D - x C = -Q := by rw [hQ]; abel
    rw [e2, ← fr, e1, inner_neg_right, inner_neg_right, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, eP, eQ] at this
    rw [hq, hh]; linarith
  have p0 : 0 < p := by rw [hp]; linarith
  have h0 : 0 < h := pos_of_mul_pos_right b1 p0.le
  have q0 : 0 < q := pos_of_mul_pos_left b2 h0.le
  have qp : q < p := by
    have k1 := det3_sq nn uu nu P
    have k2 := det3_sq nn uu nu Q
    rw [dP] at k1; rw [dQ] at k2
    refine lt_of_pow_lt_pow_left₀ 2 p0.le ?_
    rw [hp, hq]; linarith
  have uA : ⟪u, x A - O⟫ = -⟪u, P⟫ / 2 := by rw [oA, real_inner_smul_right]; ring
  have uB : ⟪u, x B - O⟫ = ⟪u, P⟫ / 2 := by rw [oB, real_inner_smul_right]; ring
  have uC : ⟪u, x C - O⟫ = ⟪u, Q⟫ / 2 - ⟪u, W⟫ / 2 := by rw [oC, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have uD : ⟪u, x D - O⟫ = -⟪u, Q⟫ / 2 - ⟪u, W⟫ / 2 := by rw [oD, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have uP : ⟪u, P⟫ ≠ 0 := by rw [hP, inner_sub_right]; exact sub_ne_zero.2 h4.symm
  obtain ⟨l, r, δ, cB, cA, cC, cD⟩ := exists_trapezoid (X := fun i => ⟪n, x i - O⟫) (Y := fun i => ⟪e, x i - O⟫) (D := fun i => ⟪u, x i - O⟫) (a := B) (b := A) (c := C) (d := D) q0 qp h0
    (by simp only [oB, real_inner_smul_right]; rw [hp]; ring) (by simp only [oA, real_inner_smul_right]; rw [hp]; ring)
    (by simp only [oC, inner_sub_right, real_inner_smul_right, nW]; rw [hq]; ring) (by simp only [oD, inner_sub_right, real_inner_smul_right, nW]; rw [hq]; ring)
    (by simp only [oB, real_inner_smul_right, eP]; ring) (by simp only [oA, real_inner_smul_right, eP]; ring)
    (by simp only [oC, inner_sub_right, real_inner_smul_right, eQ]; rw [hh]; ring) (by simp only [oD, inner_sub_right, real_inner_smul_right, eQ]; rw [hh]; ring)
    (by simp only [uA, uB]; intro h; exact uP (by linarith)) (by simp only [uA, uB, uC, uD]; intro h; exact h5 (by linarith))
  refine isRupert_of_cones (O := O) uu ee nn eu nu ne ⟨l, r, δ, fun j => ?_⟩
  by_cases jA : j = A
  · exact .inr (jA ▸ cA)
  by_cases jB : j = B
  · exact .inr (jB ▸ cB)
  by_cases jC : j = C
  · exact .inr (jC ▸ cC)
  by_cases jD : j = D
  · exact .inr (jD ▸ cD)
  left
  have ar : ∀ a b c, area (pic O n e (x a)) (pic O n e (x b)) (pic O n e (x c)) = τ * LeverPentagon.S x u a b c := by
    intro a b c
    rw [LeverPentagon.S, ← fr]
    simp only [area, pic, inner_sub_right]; simp
  refine mem_interior_of_path (convex_convexHull ℝ _) (M := 3) (v := fun i => pic O n e (x (![A, B, C, D, A] i))) (fun i => subset_convexHull ℝ _ (Set.mem_range_self (![A, B, C, D, A] i))) rfl fun i => ?_
  fin_cases i
  · exact lt_of_lt_of_eq (pos (hσ 0 j jA jB)) (ar _ _ _).symm
  · exact lt_of_lt_of_eq (pos (hσ 1 j jB jC)) (ar _ _ _).symm
  · exact lt_of_lt_of_eq (pos (hσ 2 j jC jD)) (ar _ _ _).symm
  · exact lt_of_lt_of_eq (pos (hσ 3 j jD jA)) (ar _ _ _).symm

/-! ### Corners or sides at the ends -/

section Ends

variable {ι : Type*} {X Y D : ι → ℝ} {i j : ι} {h α β : ℝ}

/-- A slow vertical motion does not matter for a point that moves horizontally to the inside. -/
theorem eventually_slow {A B w : ℝ} (S : ℝ) (hw : B * w < 0) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < A * (η * α * S + η * β) - B * (1 * w) :=
  eventually_pos (by fun_prop) (by simpa using hw)

theorem speed {S s η : ℝ} (hs : α * S + β = s) : η * α * S + η * β = η * s := by rw [← hs]; ring

/-- A pair between the two ends. -/
theorem cone_middle {kl kr ll lr : ι} (Xj : X j = -X i) (Yj : Y j = Y i) (h0 : 0 < Y i) (h1 : Y i < h) (g : 0 < X i * (D i - D j))
    (k1 : X kl ≤ 0) (k2 : 0 ≤ X kr) (k3 : Y kl = 0) (k4 : Y kr = 0) (l1 : X ll ≤ 0) (l2 : 0 ≤ X lr) (l3 : Y ll = h) (l4 : Y lr = h) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) i := by
  have h2 := sub_pos.2 h1
  rcases lt_trichotomy (X i) 0 with hi | hi | hi
  · have w : D i - D j < 0 := neg_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X ll - X j) (B := Y ll - Y j) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [l3, Yj]; exact mul_neg_of_pos_of_neg h2 w),
      eventually_slow (A := X j - X kl) (B := Y j - Y kl) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [k3, Yj, sub_zero]; exact mul_neg_of_pos_of_neg h0 w)] with η e1 e2
    refine ⟨j, ll, kl, Xj, Yj, ?_, e1, e2⟩
    rw [Xj, Yj, l3, k3]
    nlinarith [mul_nonneg h0.le (neg_nonneg.2 l1), mul_nonneg h2.le (neg_nonneg.2 k1), mul_pos h0 (neg_pos.2 hi), mul_pos h2 (neg_pos.2 hi)]
  · rw [hi, zero_mul] at g; exact absurd g (lt_irrefl _)
  · have w : 0 < D i - D j := pos_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X kr - X j) (B := Y kr - Y j) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [k4, Yj]; exact mul_neg_of_neg_of_pos (by linarith) w),
      eventually_slow (A := X j - X lr) (B := Y j - Y lr) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [l4, Yj]; exact mul_neg_of_neg_of_pos (by linarith) w)] with η e1 e2
    refine ⟨j, kr, lr, Xj, Yj, ?_, e1, e2⟩
    rw [Xj, Yj, l4, k4]
    nlinarith [mul_nonneg h0.le l2, mul_nonneg h2.le k2, mul_pos h0 hi, mul_pos h2 hi]

/-- A pair at the lower end. -/
theorem cone_bottom {m : ι} (Xj : X j = -X i) (Yi : Y i = 0) (Yj : Y j = 0) (Ym : Y m = h) (h0 : 0 < h) (g : 0 < X i * (D i - D j)) (one : α * (D i + D j) + β = 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) i := by
  rcases lt_trichotomy (X i) 0 with hi | hi | hi
  · have w : D i - D j < 0 := neg_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X m - X j) (B := Y m - Y j) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [Ym, Yj, sub_zero]; exact mul_neg_of_pos_of_neg h0 w), self_mem_nhdsWithin] with η e1 (η0 : 0 < η)
    refine ⟨j, m, i, Xj, by rw [Yi, Yj], ?_, e1, ?_⟩
    · rw [Xj, Yj, Yi, Ym]; linarith [mul_pos h0 (neg_pos.2 hi)]
    · rw [speed one, Yi, Yj, Xj]; linarith [mul_pos η0 (neg_pos.2 hi)]
  · rw [hi, zero_mul] at g; exact absurd g (lt_irrefl _)
  · have w : 0 < D i - D j := pos_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X j - X m) (B := Y j - Y m) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [Ym, Yj]; exact mul_neg_of_neg_of_pos (by linarith) w), self_mem_nhdsWithin] with η e1 (η0 : 0 < η)
    refine ⟨j, i, m, Xj, by rw [Yi, Yj], ?_, ?_, e1⟩
    · rw [Xj, Yj, Yi, Ym]; linarith [mul_pos h0 hi]
    · rw [speed one, Yi, Yj, Xj]; linarith [mul_pos η0 hi]

/-- A pair at the upper end. -/
theorem cone_top {m : ι} (Xj : X j = -X i) (Yi : Y i = h) (Yj : Y j = h) (Ym : Y m = 0) (h0 : 0 < h) (g : 0 < X i * (D i - D j)) (one : α * (D i + D j) + β = -1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) i := by
  rcases lt_trichotomy (X i) 0 with hi | hi | hi
  · have w : D i - D j < 0 := neg_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X j - X m) (B := Y j - Y m) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [Ym, Yj, sub_zero]; exact mul_neg_of_pos_of_neg h0 w), self_mem_nhdsWithin] with η e1 (η0 : 0 < η)
    refine ⟨j, i, m, Xj, by rw [Yi, Yj], ?_, ?_, e1⟩
    · rw [Xj, Yj, Yi, Ym]; linarith [mul_pos h0 (neg_pos.2 hi)]
    · rw [speed one, Yi, Yj, Xj]; linarith [mul_pos η0 (neg_pos.2 hi)]
  · rw [hi, zero_mul] at g; exact absurd g (lt_irrefl _)
  · have w : 0 < D i - D j := pos_of_mul_pos_right g hi.le
    filter_upwards [eventually_slow (A := X m - X j) (B := Y m - Y j) (w := D i - D j) (α := α) (β := β) (D i + D j) (by rw [Ym, Yj]; exact mul_neg_of_neg_of_pos (by linarith) w), self_mem_nhdsWithin] with η e1 (η0 : 0 < η)
    refine ⟨j, m, i, Xj, by rw [Yi, Yj], ?_, e1, ?_⟩
    · rw [Xj, Yj, Yi, Ym]; linarith [mul_pos h0 hi]
    · rw [speed one, Yi, Yj, Xj]; linarith [mul_pos η0 hi]

/-- A single corner at the lower end. -/
theorem cone_bottom_single {b c : ι} (Xi : X i = 0) (Yi : Y i = 0) (Yb : Y b = h) (Yc : Y c = h) (h0 : 0 < h) (Xb : 0 < X b) (Xc : X c < 0) (one : α * (D i + D i) + β = 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) i := by
  filter_upwards [self_mem_nhdsWithin] with η (η0 : 0 < η)
  refine ⟨i, b, c, by rw [Xi, neg_zero], rfl, ?_, ?_, ?_⟩
  · rw [Xi, Yi, Yb, Yc]; linarith [mul_pos Xb h0, mul_pos h0 (neg_pos.2 Xc)]
  · rw [speed one, Xi, sub_self]; linarith [mul_pos Xb η0]
  · rw [speed one, Xi, sub_self]; linarith [mul_pos (neg_pos.2 Xc) η0]

/-- A single corner at the upper end. -/
theorem cone_top_single {b c : ι} (Xi : X i = 0) (Yi : Y i = h) (Yb : Y b = 0) (Yc : Y c = 0) (h0 : 0 < h) (Xb : 0 < X b) (Xc : X c < 0) (one : α * (D i + D i) + β = -1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) i := by
  filter_upwards [self_mem_nhdsWithin] with η (η0 : 0 < η)
  refine ⟨i, c, b, by rw [Xi, neg_zero], rfl, ?_, ?_, ?_⟩
  · rw [Xi, Yi, Yb, Yc]; linarith [mul_pos Xb h0, mul_pos h0 (neg_pos.2 Xc)]
  · rw [speed one, Xi, sub_self]; linarith [mul_pos (neg_pos.2 Xc) η0]
  · rw [speed one, Xi, sub_self]; linarith [mul_pos Xb η0]

theorem exists_left_right (Xj : X j = -X i) (Yi : Y i = h) (Yj : Y j = h) : ∃ l r, X l ≤ 0 ∧ 0 ≤ X r ∧ Y l = h ∧ Y r = h ∧ (X i ≠ 0 → X l < 0 ∧ 0 < X r) := by
  rcases le_total (X i) 0 with h1 | h1
  · exact ⟨i, j, h1, by linarith, Yi, Yj, fun h2 => by have := lt_of_le_of_ne h1 h2; exact ⟨this, by linarith⟩⟩
  · exact ⟨j, i, by linarith, h1, Yj, Yi, fun h2 => by have := lt_of_le_of_ne h1 h2.symm; exact ⟨by linarith, this⟩⟩

/-- The velocities for a shadow with the lower end `k`, `k'` and the upper end `l`, `l'`. The turn about the mirror line has the speed 1, and the tilt has a small speed `η`. -/
theorem exists_ends [Finite ι] {I : ι → Prop} {k k' l l' : ι} (Xk : X k' = -X k) (Yk : Y k = 0) (Yk' : Y k' = 0) (Xl : X l' = -X l) (Yl : Y l = h) (Yl' : Y l' = h) (h0 : 0 < h)
    (gk : k = k' ∨ 0 < X k * (D k - D k')) (gl : l = l' ∨ 0 < X l * (D l - D l')) (hs : ¬ (k = k' ∧ l = l')) (hd : D k + D k' ≠ D l + D l')
    (H : ∀ i, i ≠ k → i ≠ k' → i ≠ l → i ≠ l' → I i ∨ ∃ j, X j = -X i ∧ Y j = Y i ∧ 0 < Y i ∧ Y i < h ∧ 0 < X i * (D i - D j)) :
    ∃ a r δ : ℝ, ∀ i, I i ∨ Cone X Y D a r δ i := by
  obtain ⟨α, β, one, two⟩ : ∃ α β : ℝ, α * (D k + D k') + β = 1 ∧ α * (D l + D l') + β = -1 := by
    have : D l + D l' - (D k + D k') ≠ 0 := sub_ne_zero.2 hd.symm
    refine ⟨-2 / (D l + D l' - (D k + D k')), 1 - -2 / (D l + D l' - (D k + D k')) * (D k + D k'), by ring, ?_⟩
    field_simp; ring
  obtain ⟨kl, kr, k1, k2, k3, k4, k5⟩ := exists_left_right Xk Yk Yk'
  obtain ⟨ll, lr, l1, l2, l3, l4, l5⟩ := exists_left_right Xl Yl Yl'
  have swap : ∀ {a b : ι}, X b = -X a → 0 < X a * (D a - D b) → 0 < X b * (D b - D a) := fun h1 h2 => by rw [h1]; linarith
  have bk : ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) k ∧ Cone X Y D 1 (η * α) (η * β) k' := by
    rcases gk with e | g
    · subst e
      have X0 : X k = 0 := by linarith
      have g := gl.resolve_left fun e => hs ⟨rfl, e⟩
      obtain ⟨m1, m2⟩ := l5 (left_ne_zero_of_mul g.ne')
      have := cone_bottom_single X0 Yk l4 l3 h0 m2 m1 one
      exact this.and this
    · exact (cone_bottom Xk Yk Yk' Yl h0 g one).and (cone_bottom (by linarith) Yk' Yk Yl h0 (swap Xk g) (by rw [add_comm (D k')]; exact one))
  have bl : ∀ᶠ η in 𝓝[>] (0 : ℝ), Cone X Y D 1 (η * α) (η * β) l ∧ Cone X Y D 1 (η * α) (η * β) l' := by
    rcases gl with e | g
    · subst e
      have X0 : X l = 0 := by linarith
      have g := gk.resolve_left fun e => hs ⟨e, rfl⟩
      obtain ⟨m1, m2⟩ := k5 (left_ne_zero_of_mul g.ne')
      have := cone_top_single X0 Yl k4 k3 h0 m2 m1 two
      exact this.and this
    · exact (cone_top Xl Yl Yl' Yk h0 g two).and (cone_top (by linarith) Yl' Yl Yk h0 (swap Xl g) (by rw [add_comm (D l')]; exact two))
  have all : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, I i ∨ Cone X Y D 1 (η * α) (η * β) i := by
    refine eventually_all.2 fun i => ?_
    by_cases ik : i = k
    · exact bk.mono fun η h => .inr (ik ▸ h.1)
    by_cases ik' : i = k'
    · exact bk.mono fun η h => .inr (ik' ▸ h.2)
    by_cases il : i = l
    · exact bl.mono fun η h => .inr (il ▸ h.1)
    by_cases il' : i = l'
    · exact bl.mono fun η h => .inr (il' ▸ h.2)
    rcases H i ik ik' il il' with h | ⟨j, h1, h2, h3, h4, h5⟩
    · exact Eventually.of_forall fun η => .inl h
    · exact (cone_middle h1 h2 h3 h4 h5 k1 k2 k3 k4 l1 l2 l3 l4).mono fun η h => .inr h
  obtain ⟨η, hη⟩ := all.exists
  exact ⟨1, η * α, η * β, hη⟩

end Ends

end TrapezoidShadow

open TrapezoidShadow
open KiteShadow (exists_unit inner_cross pic_inside)

theorem trapezoidShadowIsRupert : TrapezoidShadowIsRupert := by
  intro m x u A B C D hi ho P Q W h1 h2 h3 h4 h5
  obtain ⟨c, c0, uu⟩ := exists_unit ho.1
  have c2 : c * c * ⟪u, u⟫ = 1 := by rw [real_inner_smul_left, real_inner_smul_right] at uu; linarith
  refine isRupert_of_trapezoid uu hi ⟨smul_ne_zero c0.ne' ho.1, fun i => ?_⟩ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨m, k1, k2, k3⟩ := ho.2 i
    exact ⟨m, by rw [real_inner_smul_right, k1, mul_zero], k2, k3⟩
  · have : ∀ a b : ℝ³, det3 a b (c • u) = c * det3 a b u := fun a b => by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_eq_zero_of_right c h1
  · change ⟪P, W⟫ = ⟪P, c • u⟫ * ⟪W, c • u⟫
    rw [real_inner_smul_right, real_inner_smul_right]
    linear_combination c * c * h2 - ⟪P, W⟫ * c2
  · change ⟪Q, Q⟫ - ⟪Q, c • u⟫ ^ 2 < ⟪P, P⟫ - ⟪P, c • u⟫ ^ 2
    rw [real_inner_smul_right, real_inner_smul_right]
    have := mul_lt_mul_of_pos_left h3 (mul_pos c0 c0)
    have e : ∀ R : ℝ³, c * c * (⟪R, R⟫ * ⟪u, u⟫ - ⟪R, u⟫ ^ 2) = ⟪R, R⟫ - (c * ⟪R, u⟫) ^ 2 := fun R => by linear_combination ⟪R, R⟫ * c2
    rwa [e, e] at this
  · rw [real_inner_smul_left, real_inner_smul_left]
    exact fun h => h4 (mul_left_cancel₀ c0.ne' h)
  · rw [real_inner_smul_left]; exact mul_ne_zero c0.ne' h5

theorem fourVerticesWithATrapezoidShadowIsRupert : FourVerticesWithATrapezoidShadowIsRupert := by
  intro m x A B C D hi P Q W N u ho h3 h4
  have NP : ⟪N, P⟫ = 0 := by rw [inner_cross]; simp only [det3]; ring
  have PN : ⟪P, N⟫ = 0 := by rw [real_inner_comm]; exact NP
  have Nu : ⟪N, u⟫ = 0 := by simp only [u, inner_sub_right, real_inner_smul_right]; ring
  have zu : ∀ z, ⟪z, u⟫ = ⟪N, N⟫ * ⟪z, W⟫ - ⟪N, W⟫ * ⟪z, N⟫ := fun z => by simp only [u, inner_sub_right, real_inner_smul_right]
  have uu : ⟪u, u⟫ = ⟪N, N⟫ * ⟪W, u⟫ := by
    have : ⟪u, u⟫ = ⟪N, N⟫ * ⟪W, u⟫ - ⟪N, W⟫ * ⟪N, u⟫ := by nth_rewrite 1 [show u = ⟪N, N⟫ • W - ⟪N, W⟫ • N from rfl]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [this, Nu, mul_zero, sub_zero]
  refine trapezoidShadowIsRupert m x u A B C D hi ho ?_ ?_ h3 h4 fun h => ?_
  · have : det3 P Q u = ⟪N, u⟫ := by rw [inner_cross]; simp only [det3]; ring
    exact this.trans Nu
  · change ⟪P, W⟫ * ⟪u, u⟫ = ⟪P, u⟫ * ⟪W, u⟫
    rw [uu, zu P, PN]; ring
  · have h' : ⟪W, u⟫ = 0 := by rw [real_inner_comm]; exact h
    rw [h', mul_zero] at uu
    exact ho.1 (inner_self_eq_zero.1 uu)

theorem shadowWithAMirrorLineAndEndsIsRupert : ShadowWithAMirrorLineAndEndsIsRupert := by
  intro V K K' N N' u e n hK hK' hN hN' n0 eu nu ne nN eK eN eKN hp gK gN hd H
  by_cases hs : K = K' ∧ N = N'
  · obtain ⟨rfl, rfl⟩ := hs
    refine shadowWithAMirrorLineIsRupert V K N u e n hK hN n0 eu nu ne ?_ hp fun p pV pK pN => (H p pV pK pK pN pN).imp id ?_
    · simp only [inner_sub_right, inner_add_right] at nN ⊢; linarith
    · rintro ⟨q, qV, q1, q2⟩
      refine ⟨q, qV, ?_, q2⟩
      rw [← q1]; congr 1; abel
  have hd := hd.resolve_right hs
  have u0 : u ≠ 0 := by rintro rfl; simp at hd
  have e0 : e ≠ 0 := by rintro rfl; simp at eKN
  obtain ⟨a, a0, uu⟩ := exists_unit u0
  obtain ⟨b, b0, ee⟩ := exists_unit e0
  obtain ⟨c, c0, nn⟩ := exists_unit n0
  have eu' : ⟪b • e, a • u⟫ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, eu, mul_zero, mul_zero]
  have nu' : ⟪c • n, a • u⟫ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, nu, mul_zero, mul_zero]
  have ne' : ⟪c • n, b • e⟫ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, ne, mul_zero, mul_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = (1 / 2 : ℝ) • (K + K') := ⟨_, rfl⟩
  have zO : ∀ (r : ℝ) (v z : ℝ³), ⟪r • v, z - O⟫ = r * (⟪v, z⟫ - (⟪v, K⟫ + ⟪v, K'⟫) / 2) := fun r v z => by
    rw [hO, real_inner_smul_left, inner_sub_right, real_inner_smul_right, inner_add_right]; ring
  simp only [inner_sub_right, inner_add_right] at nN eK eN gK gN hd H
  have good : ∀ {p q : ℝ³}, ⟪n, p⟫ + ⟪n, q⟫ - (⟪n, K⟫ + ⟪n, K'⟫) = 0 → 0 < (⟪n, p⟫ - ⟪n, q⟫) * (⟪u, p⟫ - ⟪u, q⟫) → 0 < ⟪c • n, p - O⟫ * (⟪a • u, p - O⟫ - ⟪a • u, q - O⟫) := by
    intro p q h1 h2
    have := mul_pos (mul_pos c0 a0) h2
    have e : ⟪n, p⟫ - (⟪n, K⟫ + ⟪n, K'⟫) / 2 = (⟪n, p⟫ - ⟪n, q⟫) / 2 := by linarith
    rw [zO, zO, zO, e]; linarith
  have mir : ∀ {p q : ℝ³}, ⟪n, p⟫ + ⟪n, q⟫ - (⟪n, K⟫ + ⟪n, K'⟫) = 0 → ⟪c • n, q - O⟫ = -⟪c • n, p - O⟫ := by
    intro p q h1
    rw [zO, zO]; linear_combination c * h1
  have := isRupert_of_cones (x := fun i : V => (i : ℝ³)) (O := O) uu ee nn eu' nu' ne'
    (exists_ends (X := fun i : V => ⟪c • n, (i : ℝ³) - O⟫) (Y := fun i : V => ⟪b • e, (i : ℝ³) - O⟫) (D := fun i : V => ⟪a • u, (i : ℝ³) - O⟫) (h := b * (⟪e, N⟫ - ⟪e, K⟫))
      (k := ⟨K, hK⟩) (k' := ⟨K', hK'⟩) (l := ⟨N, hN⟩) (l' := ⟨N', hN'⟩) (mir (by ring)) (by simp only [zO]; linear_combination b / 2 * eK) (by simp only [zO]; linear_combination -b / 2 * eK)
      (mir nN) (by simp only [zO]; linear_combination b / 2 * eK) (by simp only [zO]; linear_combination b / 2 * eK - b * eN) (mul_pos b0 (sub_pos.2 eKN))
      (gK.imp (fun h => Subtype.ext h) (good (by ring))) (gN.imp (fun h => Subtype.ext h) (good nN)) (fun h => hs ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩) ?_ ?_)
  · convert this using 1
    ext z; simp
  · simp only [zO]
    intro h
    exact hd (mul_left_cancel₀ a0.ne' (by linarith))
  · rintro ⟨i, iV⟩ i1 i2 i3 i4
    rcases H i iV (fun e => i1 (Subtype.ext e)) (fun e => i2 (Subtype.ext e)) (fun e => i3 (Subtype.ext e)) (fun e => i4 (Subtype.ext e)) with ⟨t, ht⟩ | ⟨j, jV, h1, h2, h3, h4, h5⟩
    · left
      refine pic_inside (u := u) ee nn (by rw [real_inner_smul_left, eu, mul_zero]) (by rw [real_inner_smul_left, nu, mul_zero]) ne' ⟨t, ht⟩
    · refine .inr ⟨⟨j, jV⟩, mir h1, ?_, ?_, ?_, good h1 h5⟩
      · simp only [zO]; linear_combination -b * h2
      · simp only [zO]; exact mul_pos b0 (by linarith)
      · simp only [zO]; exact mul_lt_mul_of_pos_left (by linarith) b0

namespace TrapezoidShadow

/-! ### Examples -/

/-- A solid with 7 vertices. Seen along the third axis, the first four points are an isosceles trapezoid, and the other three are inside. On the long base the right end has the larger third coordinate, and on the short base the left end. -/
noncomputable def ex : Fin 7 → ℝ³ := ![!₂[-6, 0, -1], !₂[6, 0, 1], !₂[3, 6, 0], !₂[-3, 6, 2], !₂[0, 1, 5], !₂[1, 3, -5], !₂[-1, 4, 5]]

theorem ex_outline : HasOutline ex !₂[0, 0, 1] ![0, 1, 2, 3] := by
  refine ⟨fun h => ?_, fun i => ⟨(![!₂[0, -1, 0], !₂[2, 1, 0], !₂[0, 1, 0], !₂[-2, 1, 0]] : Fin 4 → ℝ³) i, ?_, ?_, fun j => ?_⟩⟩
  · have := congrArg (fun v : ℝ³ => v 2) h
    simp at this
  · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases i <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem ex_isRupert : IsRupert (univ.image ex) := by
  refine trapezoidShadowIsRupert 7 ex !₂[0, 0, 1] 0 1 2 3 (by decide) ex_outline ?_ ?_ ?_ ?_ ?_
  · simp [ex, det3]
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]; norm_num
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]; norm_num
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three]

/-- The same solid, with the formula for the view. -/
theorem ex_isRupert_of_formula : IsRupert (univ.image ex) := by
  let P := ex 1 - ex 0
  let Q := ex 2 - ex 3
  let W := ex 0 + ex 1 - (ex 2 + ex 3)
  have hN : cross P Q = !₂[0, 36, 0] := by
    ext i; fin_cases i <;> simp [P, Q, ex, cross]
    norm_num
  have hu : ⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q = (-2592 : ℝ) • !₂[0, 0, 1] := by
    rw [hN]
    ext i; fin_cases i <;> simp [W, ex, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq] <;> norm_num
  refine fourVerticesWithATrapezoidShadowIsRupert 7 ex 0 1 2 3 (by decide) ?_ ?_ ?_
  · change HasOutline ex (⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q) _
    rw [hu]
    refine ⟨smul_ne_zero (by norm_num) ex_outline.1, fun i => ?_⟩
    obtain ⟨m, k1, k2, k3⟩ := ex_outline.2 i
    exact ⟨m, by rw [real_inner_smul_right, k1, mul_zero], k2, k3⟩
  · change ⟪Q, Q⟫ * ⟪⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q, _⟫ - ⟪Q, ⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q⟫ ^ 2 <
      ⟪P, P⟫ * ⟪_, ⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q⟫ - ⟪P, ⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q⟫ ^ 2
    rw [hu]
    simp only [P, Q, ex, PiLp.inner_apply, Fin.sum_univ_three]; simp; norm_num
  · change ⟪⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q, ex 0⟫ ≠ ⟪⟪cross P Q, cross P Q⟫ • W - ⟪cross P Q, W⟫ • cross P Q, ex 1⟫
    rw [hu]
    simp [ex, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- A solid with 7 vertices. Seen along the third axis, the first five points are a pentagon with the mirror line `x = 0`, and the other two are inside. -/
noncomputable def ex2 : Finset ℝ³ := {!₂[3, 0, 1], !₂[-3, 0, 0], !₂[5, 4, 1], !₂[-5, 4, 0], !₂[0, 9, 0], !₂[0, 3, 6], !₂[0, 4, -6]}

theorem ex2_inside {v : ℝ³} {t a b c d : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (d0 : 0 < d) (h : a + b + c + d = 1)
    (e : v + t • !₂[0, 0, 1] = a • !₂[3, 0, 1] + b • !₂[-3, 0, 0] + c • !₂[0, 9, 0] + d • !₂[0, 3, 6]) : ∃ t : ℝ, v + t • !₂[0, 0, 1] ∈ interior (convexHull ℝ (ex2 : Set ℝ³)) := by
  have hi : AffineIndependent ℝ ![(!₂[3, 0, 1] : ℝ³), !₂[-3, 0, 0], !₂[0, 9, 0], !₂[0, 3, 6]] := by
    apply Noperts.affineIndependent_of_det3_ne_zero
    simp [Noperts.det3, Matrix.det_fin_three]
    norm_num
  refine ⟨t, interior_mono (convexHull_mono ?_) ((SameShadow.mem_interior_tetra hi _).2 ⟨a, b, c, d, a0, b0, c0, d0, h, e⟩)⟩
  rintro p (rfl | rfl | rfl | rfl) <;> simp [ex2]

theorem ex2_isRupert : IsRupert ex2 := by
  refine shadowWithAMirrorLineAndEndsIsRupert ex2 !₂[3, 0, 1] !₂[-3, 0, 0] !₂[0, 9, 0] !₂[0, 9, 0] !₂[0, 0, 1] !₂[0, 1, 0] !₂[1, 0, 0] (by simp [ex2]) (by simp [ex2]) (by simp [ex2]) (by simp [ex2])
    (fun h => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨!₂[-3, 0, 0], by simp [ex2], fun h => ?_, fun h => ?_⟩ (.inr ?_) (.inl rfl) (.inl ?_) ?_
  · have := congrArg (fun v : ℝ³ => v 0) h
    simp at this
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · have := congrArg (fun v : ℝ³ => v 0) h
    norm_num at this
  · have := congrArg (fun v : ℝ³ => v 0) h
    norm_num at this
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · intro v hv h1 h2 h3 _
    simp only [ex2, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, false_or] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine .inr ⟨!₂[-5, 4, 0], by simp [ex2], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    · refine .inr ⟨!₂[5, 4, 1], by simp [ex2], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    · refine .inl (ex2_inside (t := -17 / 6) (a := 1 / 6) (b := 1 / 6) (c := 1 / 6) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
      ext i; fin_cases i <;> simp <;> norm_num
    · refine .inl (ex2_inside (t := 82 / 9) (a := 1 / 9) (b := 1 / 9) (c := 5 / 18) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
      ext i; fin_cases i <;> simp <;> norm_num

end TrapezoidShadow

end MinimalityExtra
