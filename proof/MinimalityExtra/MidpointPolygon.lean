module

public import MinimalityExtra
public import MinimalityExtra.SkewAxes

/-!
# The polygon of the midpoints

A passage can be tested with the midpoints of corresponding points of the two pictures.

- `MidpointPolygon.convexHull_subset`: The convex hull of the points on the way is contained in the convex hull of the starting points. For all locally convex spaces.
- `MidpointPolygon.mem_interior`: The same for the interior.
- `endsInsideTheMidpointsAreInside`: This in coordinates.
- `passageWithMidpointsIsRupert`: The certificate for solids, with an isometry, a permutation of the vertices, and a skew-symmetric map.
- `MidpointPolygon.Example.box_isRupert`: The box with the edges 2, 4, 6.
-/

@[expose] public section

open scoped RealInnerProductSpace Pointwise
open Finset Minimality

namespace MinimalityExtra

namespace MidpointPolygon

section General

variable {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]

/-- **The points on the way.** The point `P i` moves to `Q i`, and `M i = P i + t i • (Q i - P i)` is on the way, before the end. If all ends are in the convex hull of the points `M j`, then this convex hull is contained in the convex hull of
the starting points. -/
theorem convexHull_subset {P Q : ι → E} {t : ι → ℝ} (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i < 1)
    (h : ∀ i, Q i ∈ convexHull ℝ (Set.range fun j => P j + t j • (Q j - P j))) :
    convexHull ℝ (Set.range fun j => P j + t j • (Q j - P j)) ⊆ convexHull ℝ (Set.range P) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨i₀, rfl⟩
  by_contra hn
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range P)) ((Set.finite_range P).isClosed_convexHull ℝ) hn
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => f (P j + t j • (Q j - P j))
  have h2 : f (P i) < f (P i + t i • (Q i - P i)) := ((hu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans hf).trans_le (hi i₀)
  have h3 : f (Q i) ≤ f (P i + t i • (Q i - P i)) := by
    have hc : Convex ℝ {x | f x ≤ f (P i + t i • (Q i - P i))} := convex_halfSpace_le f.toLinearMap.isLinear _
    refine convexHull_min ?_ hc (h i)
    rintro _ ⟨j, rfl⟩
    exact hi j
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at h2 h3
  have h4 : 0 < t i * (f (Q i) - f (P i)) := by linarith
  have h5 : 0 < f (Q i) - f (P i) := pos_of_mul_pos_right h4 (h0 i)
  nlinarith [mul_pos (sub_pos.2 (h1 i)) h5]

theorem mem_interior {P Q : ι → E} {t : ι → ℝ} (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i < 1)
    (h : ∀ i, Q i ∈ interior (convexHull ℝ (Set.range fun j => P j + t j • (Q j - P j)))) (i : ι) : Q i ∈ interior (convexHull ℝ (Set.range P)) :=
  interior_mono (convexHull_subset h0 h1 fun j => interior_subset (h j)) (h i)

end General

end MidpointPolygon

/-- `EndsInsideTheMidpointsAreInside` is true. -/
theorem endsInsideTheMidpointsAreInside : EndsInsideTheMidpointsAreInside :=
  fun _ _ _ _ _ ht h => MidpointPolygon.mem_interior (fun i => (ht i).1) (fun i => (ht i).2) h

namespace MidpointPolygon

theorem add_mem_interior {ι : Type*} {f : ι → Fin 2 → ℝ} {x : Fin 2 → ℝ} (b : Fin 2 → ℝ) (h : x ∈ interior (convexHull ℝ (Set.range f))) :
    b + x ∈ interior (convexHull ℝ (Set.range fun i => b + f i)) := by
  have e : (Set.range fun i => b + f i) = b +ᵥ Set.range f := by
    ext y; simp [Set.mem_vadd_set]
  rw [e, convexHull_vadd, interior_vadd]
  exact Set.vadd_mem_vadd_set h

theorem skew {S : ℝ³ →ₗ[ℝ] ℝ³} (hS : ∀ x, ⟪x, S x⟫ = 0) (x y : ℝ³) : ⟪S x, y⟫ = -⟪x, S y⟫ := by
  have h := hS (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hS, hS, real_inner_comm (S x) y] at h
  linarith

end MidpointPolygon

open MidpointPolygon

/-- `PassageWithMidpointsIsRupert` is true. -/
theorem passageWithMidpointsIsRupert : PassageWithMidpointsIsRupert := by
  intro n Y J σ p S b hS E O h
  let L := J.linearIsometryEquiv
  have hJ : ∀ y, J y = L y + J 0 := fun y => by
    have := J.map_vadd 0 y
    simpa [L] using this
  let c : Fin 2 → ℝ := fun k => ⟪p k, J 0 + S (J 0)⟫ + b k
  -- the two pictures
  let P : Fin n → Fin 2 → ℝ := fun i k => ⟪p k, Y i - S (Y i)⟫ - b k
  let Q : Fin n → Fin 2 → ℝ := fun i k => ⟪p k, J (Y (σ i)) + S (J (Y (σ i)))⟫ + b k
  have hM : ∀ j, P j + (1 / 2 : ℝ) • (Q j - P j) = fun k => ⟪p k, E j - S (O j)⟫ := by
    intro j; ext k
    simp only [P, Q, E, O, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_smul, map_sub, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have hQ : ∀ j, Q j = fun k => ⟪p k, E j - S (O j)⟫ + (⟪p k, S (E j) - O j⟫ + b k) := by
    intro j; ext k
    simp only [Q, E, O, map_smul, map_add, map_sub, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have key : ∀ i, Q i ∈ interior (convexHull ℝ (Set.range P)) := by
    refine mem_interior (t := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) fun i => ?_
    simp only [hM]
    rw [hQ i]
    exact h i
  refine passageWithSkewAxesIsRupert _ (fun k => p k + S (p k)) (fun k => L.symm (p k - S (p k))) (b + c) (fun i j => ?_) fun x hx => ?_
  · rw [L.symm.inner_map_map]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith [skew hS (p i) (p j)]
  · obtain ⟨m, -, rfl⟩ := mem_image.1 hx
    obtain ⟨i, rfl⟩ := σ.surjective m
    have h1 := add_mem_interior b (key i)
    have e1 : (fun i => b + P i) = fun i k => ⟪p k + S (p k), Y i⟫ := by
      ext i k
      simp only [P, Pi.add_apply, inner_sub_right, inner_add_left, skew hS]
      ring
    have e2 : b + Q i = fun k => ⟪L.symm (p k - S (p k)), Y (σ i)⟫ + (b + c) k := by
      ext k
      have h2 : ⟪L.symm (p k - S (p k)), Y (σ i)⟫ = ⟪p k - S (p k), L (Y (σ i))⟫ := by
        rw [← L.inner_map_map, L.apply_symm_apply]
      rw [h2]
      simp only [Q, c, Pi.add_apply, hJ (Y (σ i)), map_add, inner_add_right, inner_sub_left, skew hS]
      ring
    rw [e1, e2] at h1
    rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
    exact h1

namespace MidpointPolygon.Example

/-- The vertices of the box with the edges 2, 4, 6. -/
def box : Fin 8 → ℝ³ := ![!₂[-1, -2, -3], !₂[-1, -2, 3], !₂[-1, 2, -3], !₂[-1, 2, 3], !₂[1, -2, -3], !₂[1, -2, 3], !₂[1, 2, -3], !₂[1, 2, 3]]

/-- The third of a turn `(x, y, z) ↦ (z, x, y)`. -/
noncomputable def turn : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toAffineIsometryEquiv

theorem turn_apply (v : ℝ³) : turn v = !₂[v 2, v 0, v 1] := by
  ext k
  fin_cases k <;> simp [turn, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']; rfl

/-- The permutation of the vertices that gives corresponding corners of the two pictures the same signs. -/
def perm : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  invFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  left_inv := by decide
  right_inv := by decide

/-- **The box with the edges 2, 4, 6 is Rupert**, by `PassageWithMidpointsIsRupert` with `S = 0`. The first picture is the face with the edges 4 and 6, the second one is the face with the edges 2 and 4, and the midpoints are the corners of a
rectangle with the edges 3 and 5. -/
theorem box_isRupert : IsRupert (univ.image box) := by
  refine passageWithMidpointsIsRupert 8 box turn perm ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] 0 0 (by simp) ?_
  intro i
  set f : Fin 8 → Fin 2 → ℝ := fun j k => ⟪(![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] : Fin 2 → ℝ³) k, (1 / 2 : ℝ) • (box j + turn (box (perm j))) - (0 : ℝ³ →ₗ[ℝ] ℝ³) ((1 / 2 : ℝ) • (box j - turn (box (perm j))))⟫ with hf
  have hE : ∀ j, f j = ![![-3 / 2, -5 / 2], ![-3 / 2, 5 / 2], ![3 / 2, -5 / 2], ![3 / 2, 5 / 2], ![-3 / 2, -5 / 2], ![-3 / 2, 5 / 2], ![3 / 2, -5 / 2], ![3 / 2, 5 / 2]] j := by
    intro j; ext k
    fin_cases j <;> fin_cases k <;> simp [hf, turn_apply, box, perm, EuclideanSpace.inner_single_left] <;> norm_num
  have hm : ∀ j, f j ∈ convexHull ℝ (Set.range f) := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  rw [hE] at h0 h1 h2 h3
  have hc := convex_convexHull ℝ (Set.range f)
  have hin : ∀ s : Fin 2 → ℝ, |s 0| = 1 → |s 1| = 2 → s ∈ interior (convexHull ℝ (Set.range f)) := by
    intro s hs0 hs1
    rcases (abs_eq (by norm_num)).1 hs0 with a | a <;> rcases (abs_eq (by norm_num)).1 hs1 with b | b
    · refine SkewAxes.mem_interior_of_triangle hc h2 h3 h1 ?_ ?_ ?_ <;> simp [a, b] <;> norm_num
    · refine SkewAxes.mem_interior_of_triangle hc h0 h2 h3 ?_ ?_ ?_ <;> simp [a, b] <;> norm_num
    · refine SkewAxes.mem_interior_of_triangle hc h3 h1 h0 ?_ ?_ ?_ <;> simp [a, b] <;> norm_num
    · refine SkewAxes.mem_interior_of_triangle hc h1 h0 h2 ?_ ?_ ?_ <;> simp [a, b] <;> norm_num
  change _ ∈ interior (convexHull ℝ (Set.range f))
  refine hin _ ?_ ?_ <;> fin_cases i <;> simp [turn_apply, box, perm, EuclideanSpace.inner_single_left] <;> norm_num

end MidpointPolygon.Example

end MinimalityExtra
