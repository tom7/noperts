module

public import MinimalityExtra.SkewAxes
public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# A solid that contains a triangle around one of its shadows

- `isRupert_of_weights`: the passage, with two linear functions that are the coordinates in the triangle.
- `triangleHoldsShadowIsRupert`: the passage, with two congruent triangles.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

open SkewAxes

/-- Let `m' 0`, `m' 1` be the coordinates of the triangle `P`, `Q`, `Y` of the solid. Let `m 0`, `m 1` be vectors with the same products. If the functions
`⟪m k, v⟫ + c k` are the coordinates of points in the triangle, without the side `Q Y`, for all vertices `v`, then the solid is Rupert. -/
theorem isRupert_of_weights {V : Finset ℝ³} {P Q Y : ℝ³} (hP : P ∈ convexHull ℝ (V : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (V : Set ℝ³))
    (hY : Y ∈ convexHull ℝ (V : Set ℝ³)) {m m' : Fin 2 → ℝ³} (h : ∀ i j, ⟪m' i, m' j⟫ = ⟪m i, m j⟫) (q0 : ⟪m' 0, Q - P⟫ = 1) (q1 : ⟪m' 1, Q - P⟫ = 0)
    (y0 : ⟪m' 0, Y - P⟫ = 0) (y1 : ⟪m' 1, Y - P⟫ = 1) (c : Fin 2 → ℝ)
    (hV : ∀ v ∈ V, 0 ≤ ⟪m 0, v⟫ + c 0 ∧ 0 ≤ ⟪m 1, v⟫ + c 1 ∧ ⟪m 0, v⟫ + c 0 + (⟪m 1, v⟫ + c 1) < 1) : IsRupert V := by
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ v ∈ V, ⟪m 0, v⟫ + c 0 + (⟪m 1, v⟫ + c 1) + 2 * ε < 1 := by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨o, ho, hmax⟩ := V.exists_max_image (fun v => ⟪m 0, v⟫ + c 0 + (⟪m 1, v⟫ + c 1)) hne
    have h1 := (hV o ho).2.2
    refine ⟨(1 - (⟪m 0, o⟫ + c 0 + (⟪m 1, o⟫ + c 1))) / 3, by linarith, fun v hv => ?_⟩
    have h2 := hmax v hv
    linarith
  rw [inner_sub_right] at q0 q1 y0 y1
  have Q0 : ⟪m' 0, Q⟫ = ⟪m' 0, P⟫ + 1 := by linarith
  have Q1 : ⟪m' 1, Q⟫ = ⟪m' 1, P⟫ := by linarith
  have Y0 : ⟪m' 0, Y⟫ = ⟪m' 0, P⟫ := by linarith
  have Y1 : ⟪m' 1, Y⟫ = ⟪m' 1, P⟫ + 1 := by linarith
  refine isRupert_of_pictures (p := m') (q := m) (fun k => c k + ⟪m' k, P⟫ + ε) h fun v hv => ?_
  obtain ⟨h1, h2, -⟩ := hV v hv
  have h3 := hε v hv
  have hK : Convex ℝ (picture m' '' convexHull ℝ (V : Set ℝ³)) := (convex_convexHull ℝ _).linear_image _
  refine mem_interior_of_triangle hK ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ ⟨Y, hY, rfl⟩ ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, picture_apply, Q0, Q1, Y0, Y1] <;> linarith

/-- The coordinates in a triangle with the sides `e` and `f` from one corner, as vectors. -/
noncomputable def coordinates (e f : ℝ³) : Fin 2 → ℝ³ :=
  ![(⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ ^ 2)⁻¹ • (⟪f, f⟫ • e - ⟪e, f⟫ • f), (⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ ^ 2)⁻¹ • (⟪e, e⟫ • f - ⟪e, f⟫ • e)]

theorem coordinates_zero {e f : ℝ³} (h : ⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ ^ 2 ≠ 0) : ⟪coordinates e f 0, e⟫ = 1 ∧ ⟪coordinates e f 0, f⟫ = 0 := by
  simp only [coordinates, Matrix.cons_val_zero, real_inner_smul_left, inner_sub_left, real_inner_comm e f]
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_one₀ h]; ring
  · ring

theorem coordinates_one {e f : ℝ³} (h : ⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ ^ 2 ≠ 0) : ⟪coordinates e f 1, e⟫ = 0 ∧ ⟪coordinates e f 1, f⟫ = 1 := by
  simp only [coordinates, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, inner_sub_left, real_inner_comm e f]
  refine ⟨?_, ?_⟩
  · ring
  · rw [inv_mul_eq_one₀ h]; ring

/-- The products of the coordinates depend only on the products of the sides. -/
theorem coordinates_gram {e f e' f' : ℝ³} (h1 : ⟪e, e⟫ = ⟪e', e'⟫) (h2 : ⟪e, f⟫ = ⟪e', f'⟫) (h3 : ⟪f, f⟫ = ⟪f', f'⟫) (i j : Fin 2) :
    ⟪coordinates e f i, coordinates e f j⟫ = ⟪coordinates e' f' i, coordinates e' f' j⟫ := by
  fin_cases i <;> fin_cases j <;>
    simp only [coordinates, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_comm e f, real_inner_comm e' f', h1, h2, h3]

/-- The square of twice the area of a triangle is not zero. -/
theorem area_ne_zero {P : Fin 3 → ℝ³} (h : AffineIndependent ℝ P) :
    ⟪P 1 - P 0, P 1 - P 0⟫ * ⟪P 2 - P 0, P 2 - P 0⟫ - ⟪P 1 - P 0, P 2 - P 0⟫ ^ 2 ≠ 0 := by
  intro h0
  have key : ∀ a b : ℝ, a • (P 1 - P 0) + b • (P 2 - P 0) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have k := affineIndependent_iff.1 h univ ![-a - b, a, b] (by rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hab]; module)
    exact ⟨k 1 (mem_univ _), k 2 (mem_univ _)⟩
  obtain ⟨e, he⟩ : ∃ e, e = P 1 - P 0 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = P 2 - P 0 := ⟨_, rfl⟩
  rw [← he, ← hf] at h0 key
  have h1 : ⟪f, f⟫ • e + (-⟪e, f⟫) • f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e f]
    linear_combination ⟪f, f⟫ * h0
  have h2 : f = 0 := inner_self_eq_zero.1 (key _ _ h1).1
  exact one_ne_zero (key 0 1 (by rw [h2]; simp)).2

theorem triangleHoldsShadowIsRupert : TriangleHoldsShadowIsRupert := by
  intro V P s w hP hV hs hw h
  have e11 : ⟪P 1 - P 0, P 1 - P 0⟫ = ⟪s 1 - s 0, s 1 - s 0⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hs]
  have e22 : ⟪P 2 - P 0, P 2 - P 0⟫ = ⟪s 2 - s 0, s 2 - s 0⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hs]
  have e12 : ⟪P 1 - P 0, P 2 - P 0⟫ = ⟪s 1 - s 0, s 2 - s 0⟫ := by
    have k : ∀ a b c : ℝ³, ⟪b - a, c - a⟫ = (‖b - a‖ ^ 2 + ‖c - a‖ ^ 2 - ‖b - c‖ ^ 2) / 2 := fun a b c => by
      have h := norm_sub_sq_real (b - a) (c - a)
      rw [sub_sub_sub_cancel_right] at h
      linarith
    rw [k, k (s 0), hs, hs, hs]
  have G := area_ne_zero hP
  have G' := G
  rw [e11, e22, e12] at G'
  obtain ⟨z1, z2⟩ := coordinates_zero G
  obtain ⟨o1, o2⟩ := coordinates_one G
  obtain ⟨z1', z2'⟩ := coordinates_zero G'
  obtain ⟨o1', o2'⟩ := coordinates_one G'
  have hw' : ∀ i, ⟪coordinates (s 1 - s 0) (s 2 - s 0) i, w⟫ = 0 := fun i => by
    have a := hw 1 0
    have b := hw 2 0
    rw [real_inner_comm] at a b
    fin_cases i <;> simp only [coordinates, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      rw [real_inner_smul_left, inner_sub_left _ _ w, real_inner_smul_left, real_inner_smul_left, a, b] <;> ring
  refine isRupert_of_weights (m := coordinates (s 1 - s 0) (s 2 - s 0)) (hV 0) (hV 1) (hV 2) (coordinates_gram e11 e12 e22) z1 o1 z2 o2
    (fun k => -⟪coordinates (s 1 - s 0) (s 2 - s 0) k, s 0⟫) fun v hv => ?_
  obtain ⟨a, k, rfl, h1, a0, a1, a2⟩ := h v hv
  rw [Fin.sum_univ_three] at h1
  have e : ∀ m : ℝ³, ⟪m, ∑ l, a l • s l + k • w⟫ + -⟪m, s 0⟫ = a 1 * ⟪m, s 1 - s 0⟫ + a 2 * ⟪m, s 2 - s 0⟫ + k * ⟪m, w⟫ := fun m => by
    rw [Fin.sum_univ_three]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    linear_combination ⟪m, s 0⟫ * h1
  rw [e, e, z1', z2', o1', o2', hw', hw']
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The conditions of `TriangleHoldsShadowIsRupert` can be satisfied: a flat tetrahedron, seen along the longest edge. -/
example : IsRupert ({!₂[0, 3, 0], !₂[-4, 0, 0], !₂[4, 0, 0], !₂[0, 0, 1]} : Finset ℝ³) := by
  refine triangleHoldsShadowIsRupert _ ![!₂[0, 3, 0], !₂[-4, 0, 0], !₂[4, 0, 0]] ![!₂[0, 1, 5 / 2], !₂[0, -3, -1 / 2], !₂[0, 5, -1 / 2]] !₂[1, 0, 0] ?_ ?_ ?_ ?_ ?_
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    have e : (fun i : {i : Fin 3 // i ≠ 0} => (![!₂[0, 3, 0], !₂[-4, 0, 0], !₂[4, 0, 0]] : Fin 3 → ℝ³) i -ᵥ
        (![!₂[0, 3, 0], !₂[-4, 0, 0], !₂[4, 0, 0]] : Fin 3 → ℝ³) 0) ∘ finSuccAboveEquiv (0 : Fin 3) = ![!₂[-4, -3, 0], !₂[4, -3, 0]] := by
      ext i n; fin_cases i <;> fin_cases n <;> simp [finSuccAboveEquiv_apply]
    rw [e]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrArg (fun v : ℝ³ => v 0) hab
    have h1 := congrArg (fun v : ℝ³ => v 1) hab
    simp at h0 h1
    constructor <;> linarith
  · intro l
    refine subset_convexHull ℝ _ ?_
    fin_cases l <;> simp
  · intro i j
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨![1 / 6, 1 / 6, 2 / 3], 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]; ext n; fin_cases n <;> simp <;> norm_num
      all_goals norm_num [Fin.sum_univ_three]
    · refine ⟨![1 / 6, 13 / 24, 7 / 24], -4, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]; ext n; fin_cases n <;> simp <;> norm_num
      all_goals norm_num [Fin.sum_univ_three]
    · refine ⟨![1 / 6, 13 / 24, 7 / 24], 4, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]; ext n; fin_cases n <;> simp <;> norm_num
      all_goals norm_num [Fin.sum_univ_three]
    · refine ⟨![1 / 2, 3 / 8, 1 / 8], 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_three]; ext n; fin_cases n <;> simp <;> norm_num
      all_goals norm_num [Fin.sum_univ_three]

end MinimalityExtra

/-- info: 'MinimalityExtra.triangleHoldsShadowIsRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.triangleHoldsShadowIsRupert
