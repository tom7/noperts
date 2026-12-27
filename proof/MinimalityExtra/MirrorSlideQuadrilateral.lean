module

public import MinimalityExtra.ParallelogramShadow
public import Rupert.Similarity
public import MinimalityExtra.MirrorSlideCore

/-!
# Two views of a mirror image with a quadrilateral as shadow

A solid close to the family of the Septopert has the tip `t (p 0 + p 1 + p 2)`, the points `p l` on three perpendicular axes of the same length, and the points `A i = ∑ j, q i j • p j`. We compare it with its image
under the exchange of the axes 0 and 1. In the view along `(P, 1, 1)` the shadow is the quadrilateral `p 0`, `p 1`, `A 0`, `p 2`. The image has the same three corners `p l`, so only its fourth corner can be outside.

* `isRupert_of_weights`: If the fourth corner and all other points of the image are strictly inside, then the solid is Rupert. The three common corners have to move inward. This is impossible in the view
  `(P, 1, 1)` itself, because `p 1` and `p 2` have the same depth, but it is possible after any small tilt to `(P, 1, 1 + e)` with `e > 0`. The motion is explicit.
* `isRupert_of_corner`: The numbers. For `P = 8/5` (if `z ≤ 27/100`), `P = 27/20` (if `27/100 ≤ z`) and `P = 100` only the two sides at `A 0` matter, and each gives a linear inequality in `a`, `b`, `c` (half of the differences).
* `isRupert_solid_of_basis`: It is enough to consider the standard basis.
* `blocked_of_not_isRupert`: If the solid is not Rupert, then neither copy fits into the other one, in both views.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace SlideCore

/-- The solid: the tip `t (p 0 + p 1 + p 2)`, the points `p l`, and the points `A i = ∑ j, q i j • p j`. -/
noncomputable def solid (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : Finset ℝ³ :=
  insert (t • (p 0 + p 1 + p 2)) (univ.image p ∪ univ.image fun i => ∑ j, q i j • p j)

/-- A new order of the axes gives the same solid. -/
theorem solid_perm (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) :
    solid (fun i => p (σ i)) (fun i j => q (σ i) (σ j)) t = solid p q t := by
  have h1 : p (σ 0) + p (σ 1) + p (σ 2) = p 0 + p 1 + p 2 := by
    have := Equiv.sum_comp σ p
    rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  have h2 : ∀ i, ∑ j, q (σ i) (σ j) • p (σ j) = ∑ j, q (σ i) j • p j := fun i => Equiv.sum_comp σ fun j => q (σ i) j • p j
  have h3 : ∀ f : Fin 3 → ℝ³, (univ.image fun i => f (σ i)) = univ.image f := by
    intro f
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact (σ.surjective.exists (p := fun a => f a = x)).symm
  simp only [solid, h1, h2]
  rw [h3 p, h3 fun i => ∑ j, q i j • p j]

/-! ### Reduction to the standard basis -/

theorem solid_image (f : ℝ³ →ₗ[ℝ] ℝ³) (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : (solid p q t).image f = solid (fun i => f (p i)) q t := by
  simp only [solid, image_insert, image_union, image_image, map_smul, map_add]
  congr 3
  ext x
  simp [map_sum]

/-- The standard basis. -/
noncomputable def axis (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

/-- If the solid with the standard basis is Rupert, then so is the solid with any three perpendicular vectors of the same length. -/
theorem isRupert_solid_of_basis {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t L : ℝ} (hL : 0 < L) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (h : IsRupert (solid axis q t)) :
    IsRupert (solid p q t) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p i j with hM
  have hMM : M * M.transpose = (L ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have := hp i j
    rw [SameShadow.inner_eq_coords] at this
    simp only [hM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hd : M.det ^ 2 = (L ^ 3) ^ 2 := by
    have := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at this
    linear_combination this
  obtain ⟨k, hk0, hk2, hk3⟩ : ∃ k : ℝ, k ≠ 0 ∧ k ^ 2 = L ^ 2 ∧ M.det = k ^ 3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
    · exact ⟨L, hL.ne', rfl, h⟩
    · exact ⟨-L, neg_ne_zero.2 hL.ne', by ring, by rw [h]; ring⟩
  have hQ : k⁻¹ • M ∈ SO3 := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · change k⁻¹ • M * (k⁻¹ • M).transpose = 1
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul, ← hk2, show k⁻¹ * k⁻¹ * k ^ 2 = 1 by field_simp, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hk3]; field_simp
  refine isRupert_of_isRupert_image_rotation _ hQ _ ?_
  have e : ∀ i, (k⁻¹ • M).toEuclideanLin (p i) = (k • LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³) (axis i) := by
    intro i
    ext j
    have h1 := hp j i
    rw [SameShadow.inner_eq_coords, ← hk2] at h1
    have h2 : ((k⁻¹ • M).toEuclideanLin (p i)) j = k⁻¹ * (p j 0 * p i 0 + p j 1 * p i 1 + p j 2 * p i 2) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM]; ring
    rw [h2, h1]
    by_cases hij : j = i
    · subst hij; simp [axis]; field_simp
    · simp [axis, hij]
  rw [solid_image, show (fun i => (k⁻¹ • M).toEuclideanLin (p i)) = fun i => (k • LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³) (axis i) from funext e, ← solid_image]
  exact Noperts.isRupert_image_smul k hk0 _ h

/-! ### The motion of the three common corners -/

/-- The exchange of the axes 0 and 1. -/
def exchange : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

theorem exchange_mem : exchange ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange, Matrix.mul_apply, Fin.sum_univ_three]

theorem exchange_apply (v : ℝ³) : exchange.toEuclideanLin v = !₂[v 1, v 0, v 2] := by
  ext i
  fin_cases i <;> simp [exchange, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The view with the tilt `l (P - 1)`. -/
noncomputable def view (P l : ℝ) : ℝ³ := !₂[P, 1, 1 + l * (P - 1)]

/-- The angular velocity. -/
noncomputable def spin (P l : ℝ) : ℝ³ :=
  !₂[3 * P * ((l - 2) * (P * l - l + 2)), -(P * (31 * P * l ^ 2 - 56 * P * l + 54 * P - 31 * l ^ 2 + 62 * l - 60)),
    P * (31 * P * l ^ 2 - 62 * P * l + 66 * P - 31 * l ^ 2 + 62 * l - 60)]

/-- The velocity of the translation. -/
noncomputable def drift (P l : ℝ) : ℝ³ :=
  !₂[0, 2 * (P ^ 2 * l ^ 2 - 2 * P ^ 2 * l - 16 * P * l ^ 2 + 32 * P * l - 33 * P + 15 * l ^ 2 - 30 * l + 30),
    -(2 * (15 * P ^ 2 * l ^ 3 - 28 * P ^ 2 * l ^ 2 + 29 * P ^ 2 * l - 30 * P * l ^ 3 + 73 * P * l ^ 2 - 86 * P * l + 27 * P + 15 * l ^ 3 - 45 * l ^ 2 + 60 * l - 30))]

macro "row_ring" : tactic => `(tactic|
  (simp only [det3_expand, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply, PiLp.add_apply, axis, view, spin, drift]
   simp
   ring))

theorem row_zero_left (P l : ℝ) : det3 (axis 0 - axis 2) (cross (spin P l) (axis 0) + drift P l) (view P l) =
    3 * P * (P - 1) * (((1 - l) ^ 2 + 1) * (11 * (l * (P - 1)) + (11 * P - 8))) := by row_ring

theorem row_zero_right (P l : ℝ) : det3 (axis 1 - axis 0) (cross (spin P l) (axis 0) + drift P l) (view P l) =
    3 * P * (P - 1) * (3 * ((1 - l) ^ 2 + 1) * (3 * P - 4 - 7 * (l * (P - 1)))) := by row_ring

theorem row_one_left (P l : ℝ) : det3 (axis 1 - axis 0) (cross (spin P l) (axis 1) + drift P l) (view P l) =
    P * (P - 1) * (l * (2 - l) * (l * (P - 1) + P + 2)) := by row_ring

theorem row_one_right (P l : ℝ) (A : ℝ³) : det3 (A - axis 1) (cross (spin P l) (axis 1) + drift P l) (view P l) =
    P * (P - 1) * (l * (2 - l) * (2 * P * A 2 + A 2 + (P - 1) * A 1 - 3 * A 0 - (P - 1) - l * ((P - 1) * (2 * A 0 + A 1 - 1)))) := by row_ring

theorem row_two_left (P l : ℝ) (A : ℝ³) : det3 (axis 2 - A) (cross (spin P l) (axis 2) + drift P l) (view P l) =
    P * (P - 1) * (l * (2 - l) * (2 * P * A 1 + A 1 + (P - 1) * A 2 - 3 * A 0 - (P - 1) - l * ((P - 1) * (A 0 - A 1)))) := by row_ring

theorem row_two_right (P l : ℝ) : det3 (axis 0 - axis 2) (cross (spin P l) (axis 2) + drift P l) (view P l) =
    P * (P - 1) * (l * (2 - l) * (l * (P - 1) + P + 2)) := by row_ring

theorem turn_zero (P l : ℝ) : det3 (axis 0 - axis 2) (axis 1 - axis 0) (view P l) = l * (P - 1) + P + 2 := by row_ring

theorem turn_one (P l : ℝ) (A : ℝ³) : det3 (axis 1 - axis 0) (A - axis 1) (view P l) = (P + 1) * A 2 + 1 - A 0 - A 1 - l * ((P - 1) * (A 0 + A 1 - 1)) := by row_ring

theorem turn_two (P l : ℝ) (A : ℝ³) : det3 (axis 2 - A) (axis 0 - axis 2) (view P l) = (P + 1) * A 1 + 1 - A 0 - A 2 + l * ((P - 1) * A 1) := by row_ring

/-! ### The passage -/

theorem affineIndependent_axes {A : ℝ³} (hA : A 0 + A 1 + A 2 ≠ 1) : AffineIndependent ℝ ![axis 0, axis 1, axis 2, A] := by
  rw [affineIndependent_iff]
  intro s w h1 h2
  -- extend the weights by zero
  set g : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0 with hg
  have h3 : ∑ i, g i = 0 := by simpa [hg, Finset.sum_ite_mem] using h1
  have h4 : ∑ i, g i • (![axis 0, axis 1, axis 2, A] : Fin 4 → ℝ³) i = 0 := by
    simpa [hg, ite_smul, Finset.sum_ite_mem] using h2
  rw [Fin.sum_univ_four] at h3 h4
  have e0 := congrArg (fun v : ℝ³ => v 0) h4
  have e1 := congrArg (fun v : ℝ³ => v 1) h4
  have e2 := congrArg (fun v : ℝ³ => v 2) h4
  simp [axis] at e0 e1 e2
  have h5 : g 3 * (A 0 + A 1 + A 2 - 1) = 0 := by linear_combination e0 + e1 + e2 - h3
  have h6 : g 3 = 0 := (mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 hA)
  rw [h6] at e0 e1 e2
  have h7 : ∀ i, g i = 0 := by
    intro i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · exact h6
  intro i hi
  have := h7 i
  simpa [hg, hi] using this

/-- A point over a combination of the four corners with positive weights is over an inner point of the solid. The weights are multiplied by the sum `N` of the coordinates of the view. -/
theorem mem_interior_of_weights {V : Finset ℝ³} {A u v : ℝ³} (h0 : axis 0 ∈ V) (h1 : axis 1 ∈ V) (h2 : axis 2 ∈ V) (hAV : A ∈ V) (hA : A 0 + A 1 + A 2 ≠ 1) {N d r : ℝ} (hN : u 0 + u 1 + u 2 = N) (hN0 : 0 < N) (hd : 0 < d)
    (hr : r = 1 - (v 0 + v 1 + v 2) + d * (A 0 + A 1 + A 2 - 1)) (w0 : 0 < N * v 0 + r * u 0 - N * (d * A 0)) (w1 : 0 < N * v 1 + r * u 1 - N * (d * A 1)) (w2 : 0 < N * v 2 + r * u 2 - N * (d * A 2)) :
    ∃ s : ℝ, v + s • u ∈ interior (convexHull ℝ (V : Set ℝ³)) := by
  refine ⟨r / N, interior_mono (convexHull_mono ?_) ((SameShadow.mem_interior_tetra (affineIndependent_axes hA) _).2
    ⟨_, _, _, d, div_pos w0 hN0, div_pos w1 hN0, div_pos w2 hN0, hd, ?_, ?_⟩)⟩
  · rintro x (rfl | rfl | rfl | rfl) <;> assumption
  · field_simp
    rw [hr, ← hN]; ring
  · ext i
    fin_cases i <;> simp [axis] <;> field_simp <;> ring

theorem eventually_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < f l :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- **The passage of the mirror image in the view along `(P, 1, 1)`.** The four corners of the shadow are `axis 0`, `axis 1`, `A`, `axis 2`. Every other point of the image is over a combination of the corners with positive weights. -/
theorem isRupert_of_weights {V : Finset ℝ³} {A : ℝ³} {P : ℝ} (hP : 4 / 3 < P) (h0 : axis 0 ∈ V) (h1 : axis 1 ∈ V) (h2 : axis 2 ∈ V) (hAV : A ∈ V) (hA : A 0 + A 1 + A 2 ≠ 1)
    (c1 : 0 < (P + 1) * A 2 + 1 - A 0 - A 1) (c2 : 0 < (P + 1) * A 1 + 1 - A 0 - A 2)
    (m1 : 0 < 2 * P * A 2 + A 2 + (P - 1) * A 1 - 3 * A 0 - (P - 1)) (m2 : 0 < 2 * P * A 1 + A 1 + (P - 1) * A 2 - 3 * A 0 - (P - 1))
    (hV : ∀ v ∈ V, v = axis 0 ∨ v = axis 1 ∨ v = axis 2 ∨ ∃ d r : ℝ, 0 < d ∧ r = 1 - (v 0 + v 1 + v 2) + d * (A 0 + A 1 + A 2 - 1) ∧
      0 < (P + 2) * v 1 + r * P - (P + 2) * (d * A 0) ∧ 0 < (P + 2) * v 0 + r - (P + 2) * (d * A 1) ∧ 0 < (P + 2) * v 2 + r - (P + 2) * (d * A 2)) :
    IsRupert V := by
  have hP1 : 0 < P - 1 := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP1]
  have k1 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ v ∈ V, v = axis 0 ∨ v = axis 1 ∨ v = axis 2 ∨ ∃ s : ℝ, exchange.toEuclideanLin v + s • view P l ∈ interior (convexHull ℝ (V : Set ℝ³)) := by
    refine (Finset.eventually_all V).2 fun v hv => ?_
    rcases hV v hv with h | h | h | ⟨d, r, hd, hr, w0, w1, w2⟩
    · exact .of_forall fun _ => .inl h
    · exact .of_forall fun _ => .inr (.inl h)
    · exact .of_forall fun _ => .inr (.inr (.inl h))
    · have a0 := eventually_pos (f := fun l => (l * (P - 1) + P + 2) * v 1 + r * P - (l * (P - 1) + P + 2) * (d * A 0)) (by fun_prop) (by simpa using w0)
      have a1 := eventually_pos (f := fun l => (l * (P - 1) + P + 2) * v 0 + r * 1 - (l * (P - 1) + P + 2) * (d * A 1)) (by fun_prop) (by simpa using w1)
      have a2 := eventually_pos (f := fun l => (l * (P - 1) + P + 2) * v 2 + r * (1 + l * (P - 1)) - (l * (P - 1) + P + 2) * (d * A 2)) (by fun_prop) (by simpa using w2)
      filter_upwards [a0, a1, a2, self_mem_nhdsWithin] with l b0 b1 b2 hl
      have hl0 : 0 < l := hl
      refine .inr (.inr (.inr (mem_interior_of_weights h0 h1 h2 hAV hA (N := l * (P - 1) + P + 2) (d := d) (r := r) ?_ (by positivity) hd ?_ ?_ ?_ ?_)))
      · simp [view]; ring
      · rw [exchange_apply, hr]; simp; ring
      · rw [exchange_apply]; simpa [view] using b0
      · rw [exchange_apply]; simpa [view] using b1
      · rw [exchange_apply]; simpa [view] using b2
  have k2 := eventually_pos (f := fun l => 3 * P - 4 - 7 * (l * (P - 1))) (by fun_prop) (by simp; linarith)
  have k3 := eventually_pos (f := fun l => 2 - l) (by fun_prop) (by simp)
  have k4 := eventually_pos (f := fun l => (P + 1) * A 2 + 1 - A 0 - A 1 - l * ((P - 1) * (A 0 + A 1 - 1))) (by fun_prop) (by simpa using c1)
  have k5 := eventually_pos (f := fun l => (P + 1) * A 1 + 1 - A 0 - A 2 + l * ((P - 1) * A 1)) (by fun_prop) (by simpa using c2)
  have k6 := eventually_pos (f := fun l => 2 * P * A 2 + A 2 + (P - 1) * A 1 - 3 * A 0 - (P - 1) - l * ((P - 1) * (2 * A 0 + A 1 - 1))) (by fun_prop) (by simpa using m1)
  have k7 := eventually_pos (f := fun l => 2 * P * A 1 + A 1 + (P - 1) * A 2 - 3 * A 0 - (P - 1) - l * ((P - 1) * (A 0 - A 1))) (by fun_prop) (by simpa using m2)
  obtain ⟨l, hl, g1, g2, g3, g4, g5, g6, g7⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and (k1.and (k2.and (k3.and (k4.and (k5.and (k6.and k7))))))).exists
  have hl0 : 0 < l := hl
  have hu : view P l ≠ 0 := fun h => by
    have := congrArg (fun v : ℝ³ => v 1) h
    simp [view] at this
  have e0 : exchange.toEuclideanLin (axis 0) = axis 1 := by rw [exchange_apply]; ext i; fin_cases i <;> simp [axis]
  have e1 : exchange.toEuclideanLin (axis 1) = axis 0 := by rw [exchange_apply]; ext i; fin_cases i <;> simp [axis]
  have e2 : exchange.toEuclideanLin (axis 2) = axis 2 := by rw [exchange_apply]; ext i; fin_cases i <;> simp [axis]
  have q0 : 0 < 11 * P - 8 := by linarith only [hP1]
  refine SameShadow.isRupert_of_corners exchange_mem 0 (spin P l) (drift P l) 0 hu fun v hv => ?_
  rcases g1 v hv with rfl | rfl | rfl | h
  · refine .inr ⟨axis 0, h0, axis 1, h1, A, hAV, 0, by simp [e0], by rw [turn_one]; exact g4, ?_, ?_⟩ <;> rw [zero_smul, add_zero, zero_mul, add_zero]
    · rw [row_one_left]; positivity
    · rw [row_one_right]; positivity
  · refine .inr ⟨axis 2, h2, axis 0, h0, axis 1, h1, 0, by simp [e1], by rw [turn_zero]; positivity, ?_, ?_⟩ <;> rw [zero_smul, add_zero, zero_mul, add_zero]
    · rw [row_zero_left]; positivity
    · rw [row_zero_right]; positivity
  · refine .inr ⟨A, hAV, axis 2, h2, axis 0, h0, 0, by simp [e2], by rw [turn_two]; exact g5, ?_, ?_⟩ <;> rw [zero_smul, add_zero, zero_mul, add_zero]
    · rw [row_two_left]; positivity
    · rw [row_two_right]; positivity
  · left
    simpa using h

/-! ### The numbers -/

/-- The weights for the fourth corner of the image. The two hypotheses `h1`, `h2` are the tests at the two sides at the fourth corner of the solid. -/
theorem exists_weight {P a b c A0 A1 A2 : ℝ} (hP : 0 < P) (k0 : 0 < P * (A0 + A1 + A2 - 1) - (P + 2) * A0) (k1 : 3 / 2 < (P + 2) * A1 - (A0 + A1 + A2 - 1)) (k2 : 3 / 2 < (P + 2) * A2 - (A0 + A1 + A2 - 1))
    (h1 : a * (1 + A1 - A2) < (P * (1 - A2) + A0) * b + (P * A1 - A0) * c) (h2 : a * (1 + A2 - A1) < (P * A2 - A0) * b + (P * (1 - A1) + A0) * c)
    (hb : 2 * (P + 2) * b - 2 * (a + b + c) < 3 / 2) (hc : 2 * (P + 2) * c - 2 * (a + b + c) < 3 / 2) :
    ∃ n < 1, n * (P * (A0 + A1 + A2 - 1) - (P + 2) * A0) < P * (2 * (a + b + c)) - 2 * (P + 2) * a ∧
      2 * (P + 2) * b - 2 * (a + b + c) < n * ((P + 2) * A1 - (A0 + A1 + A2 - 1)) ∧ 2 * (P + 2) * c - 2 * (a + b + c) < n * ((P + 2) * A2 - (A0 + A1 + A2 - 1)) := by
  have k1' : 0 < (P + 2) * A1 - (A0 + A1 + A2 - 1) := by linarith only [k1, h1, h2, hb, hc]
  have k2' : 0 < (P + 2) * A2 - (A0 + A1 + A2 - 1) := by linarith only [k2, h1, h2, hb, hc]
  have hN : 0 < 2 * (P + 2) := by linarith only [hP, h1, h2, hb, hc]
  have e1 := mul_pos hN (sub_pos.2 h1)
  have e2 := mul_pos hN (sub_pos.2 h2)
  obtain ⟨n, n1, n2⟩ := _root_.exists_between (a₁ := max ((2 * (P + 2) * b - 2 * (a + b + c)) / ((P + 2) * A1 - (A0 + A1 + A2 - 1))) ((2 * (P + 2) * c - 2 * (a + b + c)) / ((P + 2) * A2 - (A0 + A1 + A2 - 1))))
    (a₂ := min 1 ((P * (2 * (a + b + c)) - 2 * (P + 2) * a) / (P * (A0 + A1 + A2 - 1) - (P + 2) * A0))) (by
      refine max_lt (lt_min ((div_lt_one k1').2 (by linarith only [k1, hb])) ?_) (lt_min ((div_lt_one k2').2 (by linarith)) ?_)
      · rw [div_lt_div_iff₀ k1' k0]; linear_combination e1
      · rw [div_lt_div_iff₀ k2' k0]; linear_combination e2)
  obtain ⟨n3, n4⟩ := max_lt_iff.1 n1
  obtain ⟨n5, n6⟩ := lt_min_iff.1 n2
  exact ⟨n, n5, (lt_div_iff₀ k0).1 n6, (div_lt_iff₀ k1').1 n3, (div_lt_iff₀ k2').1 n4⟩

/-- The errors of the nine numbers. -/
theorem near_bounds {q : Fin 3 → Fin 3 → ℝ} {z x t : ℝ} (ht : 0 ≤ t) (hq : ∀ i j, |q i j - if i = j then z else x| ≤ radius t) (i j : Fin 3) :
    (if i = j then z else x) - 3 / 500 ≤ q i j ∧ q i j ≤ (if i = j then z else x) + 3 / 500 := by
  have := abs_le.1 (hq i j)
  unfold radius at this
  constructor <;> linarith

/-- The three views `(P, 1, 1)`. The first two are for the two halves of the triangle `Tri`, and the last one is almost along the axis 0. The numbers `m`, `M` are bounds for the coefficients of `b` and `c` in the tests. -/
def View (z P m M : ℝ) : Prop :=
  P = 8 / 5 ∧ z ≤ 27 / 100 ∧ m = 27 / 50 ∧ M = 53 / 50 ∨ P = 27 / 20 ∧ 27 / 100 ≤ z ∧ m = 21 / 40 ∧ M = 33 / 40 ∨ P = 100 ∧ m = 1879 / 100 ∧ M = 8121 / 100

/-- The conditions for the view and for the fourth corner `(A0, A1, A2)` are as in `isRupert_of_weights` and `exists_weight`. -/
theorem View.sides {z x P m M A0 A1 A2 : ℝ} (hP : View z P m M) (h : Tri z x) (h0 : z - 3 / 500 ≤ A0 ∧ A0 ≤ z + 3 / 500) (h1 : x - 3 / 500 ≤ A1 ∧ A1 ≤ x + 3 / 500) (h2 : x - 3 / 500 ≤ A2 ∧ A2 ≤ x + 3 / 500) :
    4 / 3 < P ∧ 0 < P * (A0 + A1 + A2 - 1) - (P + 2) * A0 ∧ 3 / 2 < (P + 2) * A1 - (A0 + A1 + A2 - 1) ∧ 3 / 2 < (P + 2) * A2 - (A0 + A1 + A2 - 1) ∧
      0 < (P + 1) * A2 + 1 - A0 - A1 ∧ 0 < (P + 1) * A1 + 1 - A0 - A2 ∧ 0 < 2 * P * A2 + A2 + (P - 1) * A1 - 3 * A0 - (P - 1) ∧ 0 < 2 * P * A1 + A1 + (P - 1) * A2 - 3 * A0 - (P - 1) := by
  obtain ⟨t1, t2, t3⟩ := h
  rcases hP with ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨rfl, -⟩ <;> refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem View.small {z P m M a b c : ℝ} (hP : View z P m M) (ha : |a| ≤ 3 / 500) (hb : |b| ≤ 3 / 500) (hc : |c| ≤ 3 / 500) :
    2 * (P + 2) * b - 2 * (a + b + c) < 3 / 2 ∧ 2 * (P + 2) * c - 2 * (a + b + c) < 3 / 2 := by
  rw [abs_le] at ha hb hc
  rcases hP with ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith

/-- The weights of the tip. -/
theorem View.tip {z x P m M A0 A1 A2 t : ℝ} (hP : View z P m M) (h : Tri z x) (h0 : z - 3 / 500 ≤ A0 ∧ A0 ≤ z + 3 / 500) (h1 : x - 3 / 500 ≤ A1 ∧ A1 ≤ x + 3 / 500) (h2 : x - 3 / 500 ≤ A2 ∧ A2 ≤ x + 3 / 500) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 24) :
    ∃ d r : ℝ, 0 < d ∧ r = 1 - (t + t + t) + d * (A0 + A1 + A2 - 1) ∧
      0 < (P + 2) * t + r * P - (P + 2) * (d * A0) ∧ 0 < (P + 2) * t + r - (P + 2) * (d * A1) ∧ 0 < (P + 2) * t + r - (P + 2) * (d * A2) := by
  obtain ⟨t1, t2, t3⟩ := h
  refine ⟨1 / 200, _, by norm_num, rfl, ?_, ?_, ?_⟩ <;> rcases hP with ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨rfl, -⟩ <;> linarith

/-- The weights of the image of the fourth corner. -/
theorem View.first {z x P m M A0 A1 A2 : ℝ} (hP : View z P m M) (h : Tri z x) (h0 : z - 3 / 500 ≤ A0 ∧ A0 ≤ z + 3 / 500) (h1 : x - 3 / 500 ≤ A1 ∧ A1 ≤ x + 3 / 500) (h2 : x - 3 / 500 ≤ A2 ∧ A2 ≤ x + 3 / 500) :
    ∃ d r : ℝ, 0 < d ∧ r = 1 - (A0 + A1 + A2) + d * (A0 + A1 + A2 - 1) ∧
      0 < (P + 2) * A1 + r * P - (P + 2) * (d * A0) ∧ 0 < (P + 2) * A0 + r - (P + 2) * (d * A1) ∧ 0 < (P + 2) * A2 + r - (P + 2) * (d * A2) := by
  obtain ⟨t1, t2, t3⟩ := h
  rcases hP with ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨rfl, -⟩
  · exact ⟨1 / 1000, _, by norm_num, rfl, by linarith, by linarith, by linarith⟩
  · exact ⟨1 / 1000, _, by norm_num, rfl, by linarith, by linarith, by linarith⟩
  · exact ⟨1 / 5, _, by norm_num, rfl, by linarith, by linarith, by linarith⟩

/-- The weights of the last point. -/
theorem View.last {z x P m M A0 A1 A2 v0 v1 v2 : ℝ} (hP : View z P m M) (h : Tri z x) (h0 : z - 3 / 500 ≤ A0 ∧ A0 ≤ z + 3 / 500) (h1 : x - 3 / 500 ≤ A1 ∧ A1 ≤ x + 3 / 500) (h2 : x - 3 / 500 ≤ A2 ∧ A2 ≤ x + 3 / 500)
    (k0 : x - 3 / 500 ≤ v0 ∧ v0 ≤ x + 3 / 500) (k1 : x - 3 / 500 ≤ v1 ∧ v1 ≤ x + 3 / 500) (k2 : z - 3 / 500 ≤ v2 ∧ v2 ≤ z + 3 / 500) :
    ∃ d r : ℝ, 0 < d ∧ r = 1 - (v0 + v1 + v2) + d * (A0 + A1 + A2 - 1) ∧
      0 < (P + 2) * v1 + r * P - (P + 2) * (d * A0) ∧ 0 < (P + 2) * v0 + r - (P + 2) * (d * A1) ∧ 0 < (P + 2) * v2 + r - (P + 2) * (d * A2) := by
  obtain ⟨t1, t2, t3⟩ := h
  rcases hP with ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨rfl, -⟩
  · exact ⟨1 / 1000, _, by norm_num, rfl, by linarith only [h0, h1, h2, k0, k1, k2, t1, k],
      by linarith only [h0, h1, h2, k0, k1, k2, t1, t3], by linarith⟩
  · exact ⟨1 / 1000, _, by norm_num, rfl, by linarith only [h0, h1, h2, k0, k1, k2, t1, t2], by linarith, by linarith⟩
  · exact ⟨1 / 5, _, by norm_num, rfl, by linarith, by linarith, by linarith⟩

/-- **Only the two sides at the fourth corner matter.** -/
theorem isRupert_of_corner {q : Fin 3 → Fin 3 → ℝ} {z x t P m M a b c : ℝ} (hP : View z P m M) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 24) (h : Tri z x) (hq : ∀ i j, |q i j - if i = j then z else x| ≤ radius t)
    (ha : a = (q 0 0 - q 1 1) / 2) (hb : b = (q 0 1 - q 1 0) / 2) (hc : c = (q 0 2 - q 1 2) / 2)
    (h1 : a * (1 + q 0 1 - q 0 2) < (P * (1 - q 0 2) + q 0 0) * b + (P * q 0 1 - q 0 0) * c)
    (h2 : a * (1 + q 0 2 - q 0 1) < (P * q 0 2 - q 0 0) * b + (P * (1 - q 0 1) + q 0 0) * c) : IsRupert (solid axis q t) := by
  have b00 := near_bounds ht hq 0 0
  have b01 := near_bounds ht hq 0 1
  have b02 := near_bounds ht hq 0 2
  have b10 := near_bounds ht hq 1 0
  have b11 := near_bounds ht hq 1 1
  have b12 := near_bounds ht hq 1 2
  have b20 := near_bounds ht hq 2 0
  have b21 := near_bounds ht hq 2 1
  have b22 := near_bounds ht hq 2 2
  simp only [Fin.isValue, reduceIte, Fin.reduceEq] at b00 b01 b02 b10 b11 b12 b20 b21 b22
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hP.sides h b00 b01 b02
  obtain ⟨s9, s10⟩ := hP.small (a := a) (b := b) (c := c) (by rw [ha, abs_le]; constructor <;> linarith only [b00, b11])
    (by rw [hb, abs_le]; constructor <;> linarith only [b01, b10]) (by rw [hc, abs_le]; constructor <;> linarith only [b02, b12])
  obtain ⟨n, n1, n2, n3, n4⟩ := exists_weight (P := P) (by linarith only [h1, h2, s1, s9, s10]) s2 s3 s4 h1 h2 s9 s10
  have hAe : ∀ i k, (∑ j, q i j • axis j) k = q i k := by
    intro i k
    fin_cases k <;> simp [Fin.sum_univ_three, axis]
  refine isRupert_of_weights (A := ∑ j, q 0 j • axis j) (P := P) s1 (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hAe]
  · intro h'; linarith only [h1, h2, b00, b01, b02, s9, s10, h', h.1, h.2.2]
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  intro v hv
  simp only [solid, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv
  rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · -- the tip
    have e : ∀ k, (t • (axis 0 + axis 1 + axis 2)) k = t := by intro k; fin_cases k <;> simp [axis]
    simp only [e]
    exact .inr (.inr (.inr (hP.tip h b00 b01 b02 ht ht1)))
  · fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  · refine .inr (.inr (.inr ?_))
    simp only [hAe]
    fin_cases i
    · exact hP.first h b00 b01 b02
    · -- the fourth corner of the image
      refine ⟨1 - n, _, by linarith only [n1], rfl, ?_, ?_, ?_⟩ <;> simp only [Fin.mk_one]
      · linear_combination n2 - 2 * (P + 2) * ha + 2 * P * (ha + hb + hc)
      · linear_combination n3 - 2 * (P + 2) * hb + 2 * (ha + hb + hc)
      · linear_combination n4 - 2 * (P + 2) * hc + 2 * (ha + hb + hc)
    · exact hP.last h b00 b01 b02 b20 b21 b22

/-- If `a` is below all combinations of `b` and `c` with coefficients between `m` and `M`, then the image fits into the solid. -/
theorem isRupert_of_forall {q : Fin 3 → Fin 3 → ℝ} {z x t P m M : ℝ} (hP : View z P m M) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 24) (h : Tri z x)
    (hq : ∀ i j, |q i j - if i = j then z else x| ≤ radius t)
    (H : ∀ g k, m ≤ g → g ≤ M → m ≤ k → k ≤ M → (q 0 0 - q 1 1) / 2 < g * ((q 0 1 - q 1 0) / 2) + k * ((q 0 2 - q 1 2) / 2)) : IsRupert (solid axis q t) := by
  have b00 := near_bounds ht hq 0 0
  have b01 := near_bounds ht hq 0 1
  have b02 := near_bounds ht hq 0 2
  simp at b00 b01 b02
  have d1 : 0 < 1 + q 0 1 - q 0 2 := by linarith
  have d2 : 0 < 1 + q 0 2 - q 0 1 := by linarith only [b01, b02]
  refine isRupert_of_corner hP ht ht1 h hq rfl rfl rfl ?_ ?_ <;> obtain ⟨t1, t2, t3⟩ := h
  · have := H ((P * (1 - q 0 2) + q 0 0) / (1 + q 0 1 - q 0 2)) ((P * q 0 1 - q 0 0) / (1 + q 0 1 - q 0 2)) ?_ ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ d1] at this
      exact this
    · rw [le_div_iff₀ d1]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [div_le_iff₀ d1]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [le_div_iff₀ d1]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [div_le_iff₀ d1]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  · have := H ((P * q 0 2 - q 0 0) / (1 + q 0 2 - q 0 1)) ((P * (1 - q 0 1) + q 0 0) / (1 + q 0 2 - q 0 1)) ?_ ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ d2] at this
      exact this
    · rw [le_div_iff₀ d2]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [div_le_iff₀ d2]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [le_div_iff₀ d2]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    · rw [div_le_iff₀ d2]; rcases hP with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith only [b00, b01, b02, t1,
        t3]

/-! ### Both directions -/

theorem blocked_of_view {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {z x t L P m M : ℝ} (hP : View z P m M) (hL : 0 < L)
    (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 24) (h : Tri z x) (hq : ∀ i j, |q i j - if i = j then z else x| ≤ radius t) (hR : ¬ IsRupert (solid p q t)) :
    Blocked m M ((q 0 0 - q 1 1) / 2) ((q 0 1 - q 1 0) / 2) ((q 0 2 - q 1 2) / 2) := by
  constructor
  · by_contra hc
    push Not at hc
    exact hR (isRupert_solid_of_basis hL hp (isRupert_of_forall hP ht ht1 h hq hc))
  · by_contra hc
    push Not at hc
    -- the solid in the image is the image in the solid, after a renumbering
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have s0 : σ 0 = 1 := by decide
    have s1 : σ 1 = 0 := by decide
    have s2 : σ 2 = 2 := by decide
    refine hR ?_
    rw [← solid_perm σ]
    refine isRupert_solid_of_basis hL (fun i j => by rw [hp]; simp only [σ.injective.eq_iff]) (isRupert_of_forall hP ht ht1 h (fun i j => ?_) fun g k g1 g2 k1 k2 => ?_)
    · have := hq (σ i) (σ j)
      simpa only [σ.injective.eq_iff] using this
    · simp only [s0, s1, s2]
      linarith [hc g k g1 g2 k1 k2]

/-- **The two quadrilateral views.** If the solid is not Rupert, then neither copy fits into the other one in the view along `(8/5, 1, 1)` or `(27/20, 1, 1)` (this depends on `z`), and in the view along `(100, 1, 1)`. The numbers `a`, `b`, `c`
are half of the differences between the solid and its image under the exchange of the axes 0 and 1. -/
theorem blocked_of_not_isRupert {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {z x t L : ℝ} (hL : 0 < L) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0)
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 24) (h : Tri z x) (hq : ∀ i j, |q i j - if i = j then z else x| ≤ radius t) (hR : ¬ IsRupert (solid p q t)) :
    ∃ m M κ, Range z m M κ ∧ Blocked m M ((q 0 0 - q 1 1) / 2) ((q 0 1 - q 1 0) / 2) ((q 0 2 - q 1 2) / 2) ∧
      Blocked (1879 / 100) (8121 / 100) ((q 0 0 - q 1 1) / 2) ((q 0 1 - q 1 0) / 2) ((q 0 2 - q 1 2) / 2) := by
  have k := blocked_of_view (.inr (.inr ⟨rfl, rfl, rfl⟩)) hL hp ht ht1 h hq hR
  rcases le_total z (27 / 100) with hz | hz
  · exact ⟨_, _, _, .inl ⟨hz, rfl, rfl, rfl⟩, blocked_of_view (.inl ⟨rfl, hz, rfl, rfl⟩) hL hp ht ht1 h hq hR, k⟩
  · exact ⟨_, _, _, .inr ⟨hz, rfl, rfl, rfl⟩, blocked_of_view (.inr (.inl ⟨rfl, hz, rfl, rfl⟩)) hL hp ht ht1 h hq hR, k⟩

end SlideCore
