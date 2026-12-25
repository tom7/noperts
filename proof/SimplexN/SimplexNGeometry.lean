module

public import SimplexN.SimplexNVertices

/-!
# Distances between the vertices

The table of squared distances (`dist_vertex`), the number of vertices (`card`), and
the proof that the simplex is solid (`affineSpan_solid`).
-/

@[expose] public section

namespace SimplexN

open scoped RealInnerProductSpace

local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {k : ℕ}

/-! ## Distances -/

/-- The constant part of the new vertices, times 14. -/
theorem shift_eq (k : ℕ) : 2 * √198 * (1 / (√(198 + k) + √198)) +
    k * (1 / (√(198 + k) + √198)) ^ 2 = 1 := by
  have h : √(198 + k) ^ 2 = 198 + k := Real.sq_sqrt (by positivity)
  have h' : √198 ^ 2 = 198 := Real.sq_sqrt (by norm_num)
  have p : 0 < √(198 + k) + √198 := by positivity
  field_simp
  linear_combination h' - h

theorem sum_extra (i j : Fin k) :
    ∑ l, extra i l * extra j l = ((if i = j then 198 else 0) + 1) / 196 := by
  have h' : √198 * √198 = 198 := Real.mul_self_sqrt (by norm_num)
  have h := shift_eq k
  set b := 1 / (√(198 + k) + √198)
  have e (l : Fin k) : extra i l * extra j l =
      ((if i = l then (if j = l then √198 * √198 else 0) else 0) +
        (if i = l then √198 * b else 0) + (if j = l then √198 * b else 0) + b ^ 2) / 196 := by
    simp only [extra]
    split_ifs <;> ring
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h',
    eq_comm (a := j) (b := i)]
  split_ifs <;> linear_combination h / 196

theorem norm_old (i : Fin 6) : ‖Simplex5.vertex i‖ ^ 2 = 197/196 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [Simplex5.vertex, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five] <;>
    nlinarith [hs]

theorem dist_vertex (a b : Label k) : ‖vertex a - vertex b‖ ^ 2 = (len a b : ℝ) / 49 := by
  have new (i : Fin k) : ∑ l, extra i l ^ 2 = 199/196 := by
    simp only [sq, sum_extra, ite_true]
    norm_num
  by_cases ne : a = b
  · rw [ne, sub_self, len_self]
    simp
  rcases a with i | i <;> rcases b with j | j <;> simp only [vertex, pt_sub, norm_pt]
  · have e : i ≠ j := fun e => ne (e ▸ rfl)
    have l : len (.inl i : Label k) (.inl j) = Simplex5.len i j := by
      simp only [len, Simplex5.len, ite_eq_right ne, ite_eq_right e]
      exact if_congr Iff.rfl rfl rfl
    rw [l, Simplex5.dist_vertex]
    simp
  · rw [len_opposite (a := (.inl i : Label k)) (b := .inr j) id]
    simp only [zero_sub, sub_zero, Pi.neg_apply, neg_sq, new, norm_old]
    norm_num
  · rw [len_opposite (a := (.inr i : Label k)) (b := .inl j) id]
    simp only [zero_sub, sub_zero, norm_neg, new, norm_old]
    norm_num
  · have e : i ≠ j := fun e => ne (e ▸ rfl)
    rw [len_opposite (a := (.inr i : Label k)) (b := .inr j) e]
    have s (l : Fin k) : (extra i - extra j) l ^ 2 =
        extra i l ^ 2 - 2 * (extra i l * extra j l) + extra j l ^ 2 := by
      rw [Pi.sub_apply]
      ring
    simp only [s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, new,
      sum_extra, ite_eq_right e]
    norm_num

theorem dist_same {a b : Label k} (ne : a ≠ b) (h : ClassEq a b) :
    ‖vertex a - vertex b‖ ^ 2 = 3 := by
  rw [dist_vertex, len_same ne h]
  norm_num

theorem dist_opposite {a b : Label k} (h : ¬ ClassEq a b) : ‖vertex a - vertex b‖ ^ 2 = 99/49 := by
  rw [dist_vertex, len_opposite h]
  norm_num

theorem dist_le_three (a b : Label k) : ‖vertex a - vertex b‖ ^ 2 ≤ 3 := by
  rw [dist_vertex]
  have h : (len a b : ℝ) ≤ 147 := by exact_mod_cast len_le a b
  linarith

/-- The dot product of two edges at the vertex `u`. -/
theorem inner_edges (u v w : Label k) : ⟪vertex v - vertex u, vertex w - vertex u⟫ =
    ((len v u : ℝ) + len w u - len v w) / 98 := by
  have h := norm_sub_sq_real (vertex v - vertex u) (vertex w - vertex u)
  rw [sub_sub_sub_cancel_right, dist_vertex, dist_vertex, dist_vertex] at h
  linarith

theorem inner_edges_ge {u v w : Label k} (hv : v ≠ u) (hw : w ≠ u) :
    51/98 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  have t : len v w + 51 ≤ len v u + len w u := by
    have := len_le v w
    have := le_len hv
    have := le_len hw
    omega
  have h : (len v w : ℝ) + 51 ≤ len v u + len w u := by exact_mod_cast t
  rw [inner_edges]
  linarith

/-- No angle between two edges is obtuse. -/
theorem inner_edges_nonneg (u v w : Label k) :
    0 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  by_cases hv : v = u
  · rw [hv, sub_self, inner_zero_left]
  by_cases hw : w = u
  · rw [hw, sub_self, inner_zero_right]
  exact le_trans (by norm_num) (inner_edges_ge hv hw)

/-! ## The simplex is solid -/

theorem vertex_injective : Function.Injective (vertex (k := k)) := by
  intro a b e
  by_contra ne
  have h := dist_vertex a b
  rw [e, sub_self, norm_zero] at h
  have l : (99 : ℝ) ≤ len a b := by exact_mod_cast le_len ne
  linarith

theorem card (k : ℕ) : (solid k).card = (k + 5) + 1 := by
  classical
  rw [solid, Finset.card_image_of_injective _ vertex_injective]
  simp
  omega

/-- The vertices do not lie in a hyperplane. The old ones span the old
coordinates by the 5D result. -/
theorem affineSpan_solid : affineSpan ℝ (solid k : Set (E (k + 5))) = ⊤ := by
  rw [coe_solid, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.range_nonempty _), eq_top_iff]
  set D := vectorSpan ℝ (Set.range (vertex (k := k)))
  -- Points with only old coordinates.
  have old (x : E 5) : pt (k := k) 0 x ∈ D := by
    have t : vectorSpan ℝ (Set.range Simplex5.vertex) = ⊤ := by
      rw [← direction_affineSpan, ← Simplex5.coe_vertices, Simplex5.affineSpan_vertices,
        AffineSubspace.direction_top]
    have le : vectorSpan ℝ (Set.range Simplex5.vertex) ≤
        D.comap (ptL ∘ₗ LinearMap.inr ℝ _ _) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      have h := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := vertex (k := k)) (.inl i))
        (Set.mem_range_self (.inl j))
      simpa [vertex, pt_sub, ptL] using h
    exact le (t ▸ Submodule.mem_top : x ∈ _)
  have new (i : Fin k) : pt (extra i) 0 ∈ D := by
    have h := D.add_mem (vsub_mem_vectorSpan ℝ ⟨.inr i, rfl⟩ ⟨.inl 0, rfl⟩)
      (old (Simplex5.vertex 0))
    simpa [vertex] using h
  -- The sum of the new vertices is a multiple of the vector of ones.
  let N : Submodule ℝ (Fin k → ℝ) := D.comap (ptL ∘ₗ LinearMap.inl ℝ _ _)
  have mem (i) : extra i ∈ N := new i
  set b := 1 / (√(198 + k) + √198) with hb
  have b0 : 0 < b := by positivity
  have ones : (fun _ => 1 : Fin k → ℝ) ∈ N := by
    have h := N.smul_mem (14 / (√198 + k * b)) (N.sum_mem fun i (_ : i ∈ Finset.univ) => mem i)
    convert h using 1
    ext j
    have p : 0 < √198 + k * b := by positivity
    simp only [Pi.smul_apply, Finset.sum_apply, extra, ← hb, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    field_simp
  have single (i : Fin k) : Pi.single i (1 : ℝ) ∈ N := by
    have h := N.smul_mem (1 / √198) (N.sub_mem (N.smul_mem 14 (mem i)) (N.smul_mem b ones))
    convert h using 1
    ext j
    have p : 0 < √198 := by positivity
    simp only [Pi.smul_apply, Pi.sub_apply, extra, ← hb, smul_eq_mul, Pi.single_apply,
      eq_comm (a := j)]
    split_ifs <;> field_simp <;> ring
  have all (y : Fin k → ℝ) : y ∈ N := by
    rw [← Finset.univ_sum_single y]
    refine N.sum_mem fun i _ => ?_
    have h := N.smul_mem (y i) (single i)
    rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h
  intro z _
  have e : z = pt (fun i => z (Fin.castAdd 5 i)) 0 +
      pt 0 (WithLp.toLp 2 fun i => z (Fin.natAdd k i)) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pt]
  rw [e]
  exact D.add_mem (all _) (old _)

end SimplexN
