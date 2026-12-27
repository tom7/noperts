module

public import MinimalityExtra.SymmetricBipyramid
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The symmetries of a nopert with seven vertices

The octahedron has the opposite pairs `03`, `14`, `25`, and the cap `6` is on the face `012`. The pairs that are not edges
are `03`, `14`, `25`, `36`, `46`, `56`. Each of them contains a vertex with four edges, `3`, `4` or `5`, and
`not_edge_of_four` applies. A symmetry maps these pairs to each other. The vertex `6` is in three of them and every other vertex is in
at most two, so `6` is fixed, and `{0, 1, 2}` is mapped to itself (`exists_perm`).

The points `0, 1, 2, 6` do not lie in a plane, so an affine map is determined by its values there (`ext_cap`). This gives
at most `3! = 6` symmetries. A symmetry that exchanges two of the points `0, 1, 2` agrees with a reflection at all four points
(`exists_mirror`). For all others, the third power fixes the four points.
-/

@[expose] public section

namespace MinimalityExtra.SevenVertexSymmetries

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.SymmetricTricapped

variable {x : Fin 7 → ℝ³}

/-! ### The pairs that are not edges -/

/-- The vertex `i` has the four neighbors `a, p, b, q`, in this order around it. A vertex `k` that is on none of the four
faces at `i` is not joined to `i` by an edge. -/
theorem not_edge_of_four {i a b p q k : Fin 7} (F1 : Face x {i, a, p}) (F2 : Face x {i, a, q}) (F3 : Face x {i, b, p})
    (F4 : Face x {i, b, q}) (n1 : b ∉ ({i, a, p} : Finset (Fin 7))) (n2 : k ∉ ({i, a, p} : Finset (Fin 7)))
    (n3 : q ∉ ({i, a, p} : Finset (Fin 7))) (n4 : k ∉ ({i, a, q} : Finset (Fin 7)))
    (n5 : p ∉ ({i, a, q} : Finset (Fin 7))) (n6 : a ∉ ({i, b, p} : Finset (Fin 7)))
    (n7 : k ∉ ({i, b, p} : Finset (Fin 7))) (n8 : q ∉ ({i, b, p} : Finset (Fin 7)))
    (n9 : k ∉ ({i, b, q} : Finset (Fin 7))) (n10 : p ∉ ({i, b, q} : Finset (Fin 7))) : ¬ Edge x i k := by
  obtain ⟨φ₁, h1⟩ := F1
  obtain ⟨φ₂, h2⟩ := F2
  obtain ⟨φ₃, h3⟩ := F3
  obtain ⟨φ₄, h4⟩ := F4
  rintro ⟨ψ, hψ, zi, zk, l, hl⟩
  have ex : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ), φ (x i) = 0 → ∀ j, φ.linear (x j - x i) = φ (x j) := fun φ h0 j => by
    have := φ.linear_apply_vsub (x j) (x i)
    rw [vsub_eq_sub, vsub_eq_sub] at this
    rw [this, h0, sub_zero]
  have e1 := ex φ₁ ((h1 i).1 (by simp))
  have e2 := ex φ₂ ((h2 i).1 (by simp))
  have e3 := ex φ₃ ((h3 i).1 (by simp))
  have a1 := (h1 a).1 (by simp)
  have a2 := (h1 p).1 (by simp)
  have a3 := (h1 q).2 n3
  have b1 := (h2 a).1 (by simp)
  have b2 := (h2 q).1 (by simp)
  have b3 := (h2 p).2 n5
  have c1 := (h3 b).1 (by simp)
  have c2 := (h3 p).1 (by simp)
  have c3 := (h3 a).2 n6
  have c4 := (h3 q).2 n8
  have d1 := (h4 b).1 (by simp)
  have d2 := (h4 q).1 (by simp)
  have d3 := (h4 p).2 n10
  have hdet : Minimality.det3 (x a - x i) (x p - x i) (x q - x i) ≠ 0 := by
    apply Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have g1 := congrArg φ₁.linear hc
    have g2 := congrArg φ₂.linear hc
    have g3 := congrArg φ₃.linear hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, e1, e2, e3, a1, a2, b1, b2, c2, mul_zero, zero_add,
      add_zero] at g1 g2 g3
    have i2 := (mul_eq_zero.1 g1).resolve_right a3.ne
    have i1 := (mul_eq_zero.1 g2).resolve_right b3.ne
    rw [i2, zero_mul, add_zero] at g3
    have i0 := (mul_eq_zero.1 g3).resolve_right c3.ne
    intro j; fin_cases j
    exacts [i0, i1, i2]
  obtain ⟨r, s, t, hk⟩ := HalfTurn.exists_coord hdet (x k - x i)
  obtain ⟨r', s', t', hb⟩ := HalfTurn.exists_coord hdet (x b - x i)
  have val : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ), φ (x i) = 0 → ∀ (j : Fin 7) (r s t : ℝ),
      x j - x i = r • (x a - x i) + s • (x p - x i) + t • (x q - x i) →
      φ (x j) = r * φ (x a) + s * φ (x p) + t * φ (x q) := fun φ h0 j r s t h => by
    have := congrArg φ.linear h
    simpa only [map_add, map_smul, smul_eq_mul, ex φ h0] using this
  have k1 := (h1 k).2 n2
  have k2 := (h2 k).2 n4
  have k3 := (h3 k).2 n7
  have k4 := (h4 k).2 n9
  have k5 := (h1 b).2 n1
  rw [val φ₁ ((h1 i).1 (by simp)) k r s t hk, a1, a2] at k1
  rw [val φ₂ ((h2 i).1 (by simp)) k r s t hk, b1, b2] at k2
  rw [val φ₃ ((h3 i).1 (by simp)) k r s t hk, c2] at k3
  rw [val φ₄ ((h4 i).1 (by simp)) k r s t hk, d2] at k4
  rw [val φ₁ ((h1 i).1 (by simp)) b r' s' t' hb, a1, a2] at k5
  rw [val φ₃ ((h3 i).1 (by simp)) b r' s' t' hb, c2] at c1
  rw [val φ₄ ((h4 i).1 (by simp)) b r' s' t' hb, d2] at d1
  have hb' := hψ b
  rw [val ψ zi b r' s' t' hb] at hb'
  rw [val ψ zi k r s t hk] at zk
  obtain ⟨y1, y2, y3⟩ := HalfTurn.diag_signs (a4 := φ₄ (x a)) (hψ a) (hψ p) (hψ q) hb' zk a3 (by linarith) b3
    (by linarith) (by linarith) c3 c4 (by linarith) (by linarith) d3 (by linarith) (by linarith)
  obtain ⟨r'', s'', t'', hl'⟩ := HalfTurn.exists_coord hdet (x l - x i)
  rw [val ψ zi l r'' s'' t'' hl', y1, y2, y3] at hl
  simp at hl

/-- The faces of an octahedron with a cap. -/
abbrev ofs : List (Finset (Fin 7)) :=
  [{0, 1, 6}, {1, 2, 6}, {0, 2, 6}, {0, 1, 5}, {1, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}]

/-- The pairs that are not edges. -/
def O (i j : Fin 7) : Prop :=
  (i, j) ∈ ([(3, 0), (4, 1), (5, 2), (3, 6), (4, 6), (5, 6), (0, 3), (1, 4), (2, 5), (6, 3), (6, 4),
    (6, 5)] : List (Fin 7 × Fin 7))

instance : DecidableRel O := fun i j => by unfold O; infer_instance

theorem edge_of_not_O (H : ∀ f ∈ ofs, Face x f) {i j : Fin 7} (h : ¬ O i j) : Edge x i j := by
  have key : ∀ i j : Fin 7, ¬ O i j → ∃ f ∈ ofs, i ∈ f ∧ j ∈ f ∧ ∃ k, k ∉ f := by decide
  obtain ⟨f, hf, hi, hj, k, hk⟩ := key i j h
  obtain ⟨φ, hφ⟩ := H f hf
  refine ⟨φ, fun l => ?_, (hφ i).1 hi, (hφ j).1 hj, k, (hφ k).2 hk⟩
  by_cases hl : l ∈ f
  exacts [((hφ l).1 hl).le, ((hφ l).2 hl).le]

theorem not_edge_of_O (H : ∀ f ∈ ofs, Face x f) {i j : Fin 7} (h : O i j) : ¬ Edge x i j := by
  have h3 : ∀ k, (k = 0 ∨ k = 6) → ¬ Edge x 3 k := by
    rintro k (rfl | rfl) <;>
      exact not_edge_of_four (a := 1) (p := 2) (b := 4) (q := 5) (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
        (H _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have h4 : ∀ k, (k = 1 ∨ k = 6) → ¬ Edge x 4 k := by
    rintro k (rfl | rfl) <;>
      exact not_edge_of_four (a := 0) (p := 2) (b := 3) (q := 5) (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
        (H _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have h5 : ∀ k, (k = 2 ∨ k = 6) → ¬ Edge x 5 k := by
    rintro k (rfl | rfl) <;>
      exact not_edge_of_four (a := 0) (p := 1) (b := 3) (q := 4) (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
        (H _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have key : ∀ i j : Fin 7, O i j → (i = 3 ∧ (j = 0 ∨ j = 6) ∨ i = 4 ∧ (j = 1 ∨ j = 6) ∨ i = 5 ∧ (j = 2 ∨ j = 6)) ∨
      (j = 3 ∧ (i = 0 ∨ i = 6) ∨ j = 4 ∧ (i = 1 ∨ i = 6) ∨ j = 5 ∧ (i = 2 ∨ i = 6)) := by decide
  rcases key i j h with (⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩) | (⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩)
  exacts [h3 _ t, h4 _ t, h5 _ t, fun h => h3 _ t h.symm, fun h => h4 _ t h.symm, fun h => h5 _ t h.symm]

/-! ### The tip of the cap and its neighbors -/

/-- The neighbors of the tip of the cap are `0, 1, 2`. -/
def nb (i : Fin 3) : Fin 7 := i.castLE (by norm_num)

theorem nb_injective : Function.Injective nb := by decide

/-- A symmetry fixes the tip of the cap and permutes its neighbors. -/
theorem exists_perm (H : ∀ f ∈ ofs, Face x f) (hinj : Function.Injective x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ i, ∃ j, g (x i) = x j) :
    g (x 6) = x 6 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, g (x (nb i)) = x (nb (σ i)) := by
  choose s hs using hg
  have sinj : Function.Injective s := fun i j h => hinj (g.injective (by rw [hs, hs, h]))
  have sO : ∀ i j, O i j → O (s i) (s j) := by
    intro i j h
    by_contra h'
    obtain ⟨φ, h1, h2, h3, k, hk⟩ := edge_of_not_O H h'
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 sinj) k
    refine not_edge_of_O H h ⟨φ.comp g.toAffineMap, fun k => ?_, ?_, ?_, l, ?_⟩ <;>
      simpa [hs] using by first | exact h1 _ | assumption
  have T : ∀ p a b c : Fin 7, O p a → O p b → O p c → a ≠ b → a ≠ c → b ≠ c → p = 6 := by decide
  have s6 : s 6 = 6 := T _ _ _ _ (sO 6 3 (by decide)) (sO 6 4 (by decide)) (sO 6 5 (by decide))
    (sinj.ne (by decide)) (sinj.ne (by decide)) (sinj.ne (by decide))
  have U : ∀ a b : Fin 7, O 6 a → O a b → b ≠ 6 → ∃ j, b = nb j := by decide
  have V : ∀ i : Fin 3, ∃ a, O 6 a ∧ O a (nb i) ∧ nb i ≠ 6 := by decide
  have hσ : ∀ i, ∃ j, s (nb i) = nb j := by
    intro i
    obtain ⟨a, h1, h2, h3⟩ := V i
    exact U (s a) _ (s6 ▸ sO _ _ h1) (sO _ _ h2) (s6 ▸ sinj.ne h3)
  choose σ hσ using hσ
  have σinj : Function.Injective σ := fun i j h => nb_injective (sinj (by rw [hσ, hσ, h]))
  exact ⟨by rw [hs, s6], Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σinj), fun i => by
    rw [hs, hσ]; rfl⟩

/-- An affine map is determined by its values at the tip of the cap and at the three neighbors. -/
theorem ext_cap (H : ∀ f ∈ ofs, Face x f) {f g : ℝ³ →ᵃ[ℝ] ℝ³} (h6 : f (x 6) = g (x 6))
    (h : ∀ i, f (x (nb i)) = g (x (nb i))) : f = g := by
  obtain ⟨φ₁, h1⟩ := H {0, 1, 6} (by decide)
  obtain ⟨φ₂, h2⟩ := H {1, 2, 6} (by decide)
  obtain ⟨φ₃, h3⟩ := H {0, 2, 6} (by decide)
  have li : LinearIndependent ℝ fun i : Fin 3 => x (nb i) - x 6 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    change c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) = 0 at hc
    have g1 := congrArg φ₁.linear hc
    have g2 := congrArg φ₂.linear hc
    have g3 := congrArg φ₃.linear hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, SymmetricBipyramid.lin_sub] at g1 g2 g3
    rw [(h1 0).1 (by decide), (h1 1).1 (by decide), (h1 6).1 (by decide)] at g1
    rw [(h2 1).1 (by decide), (h2 2).1 (by decide), (h2 6).1 (by decide)] at g2
    rw [(h3 0).1 (by decide), (h3 2).1 (by decide), (h3 6).1 (by decide)] at g3
    have n1 := (h1 2).2 (by decide)
    have n2 := (h2 0).2 (by decide)
    have n3 := (h3 1).2 (by decide)
    intro i; fin_cases i
    · exact (mul_eq_zero.1 (by linarith : c 0 * φ₂ (x 0) = 0)).resolve_right n2.ne
    · exact (mul_eq_zero.1 (by linarith : c 1 * φ₃ (x 1) = 0)).resolve_right n3.ne
    · exact (mul_eq_zero.1 (by linarith : c 2 * φ₁ (x 2) = 0)).resolve_right n1.ne
  have hl : f.linear = g.linear := by
    refine LinearMap.ext_on_range (li.span_eq_top_of_card_eq_finrank (by simp)) fun i => ?_
    have a := f.linear_apply_vsub (x (nb i)) (x 6)
    have b := g.linear_apply_vsub (x (nb i)) (x 6)
    rw [vsub_eq_sub] at a b
    rw [a, b, h, h6]
  ext1 y
  have a := f.map_vadd (x 6) (y - x 6)
  have b := g.map_vadd (x 6) (y - x 6)
  rw [vadd_eq_add, sub_add_cancel] at a b
  rw [a, b, hl, h6]

/-! ### Mirrors and third turns -/

/-- The reflection in the plane `⟪n, y⟫ = c`. -/
noncomputable def mirror (n : ℝ³) (c : ℝ) : ℝ³ →ᵃ[ℝ] ℝ³ where
  toFun y := y - (2 * (⟪n, y⟫ - c)) • n
  linear := LinearMap.id - (2 : ℝ) • (innerₛₗ ℝ n).smulRight n
  map_vadd' p v := by
    simp only [vadd_eq_add, inner_add_right, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    module

/-- An isometry that exchanges two points `p` and `q` agrees with a reflection at `p`, at `q` and at all its fixed points. -/
theorem exists_mirror (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) {p q : ℝ³} (hpq : p ≠ q) (hp : g p = q) (hq : g q = p) :
    ∃ (n : ℝ³) (c : ℝ), ‖n‖ = 1 ∧ g p = mirror n c p ∧ g q = mirror n c q ∧ ∀ r, g r = r → g r = mirror n c r := by
  have a0 : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hpq)
  have sq : ⟪p - q, p - q⟫ = ‖p - q‖ * ‖p - q‖ := real_inner_self_eq_norm_mul_norm _
  have e : ⟪p - q, p - q⟫ = ⟪p, p⟫ - 2 * ⟪p, q⟫ + ⟪q, q⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm p q]; ring
  refine ⟨‖p - q‖⁻¹ • (p - q), ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2), ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ a0]
  · rw [hp]
    change q = p - (2 * (⟪‖p - q‖⁻¹ • (p - q), p⟫ - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2))) • ‖p - q‖⁻¹ • (p - q)
    rw [smul_smul, real_inner_smul_left, inner_sub_left, real_inner_comm p q]
    have : 2 * (‖p - q‖⁻¹ * (⟪p, p⟫ - ⟪p, q⟫) - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2)) * ‖p - q‖⁻¹ = 1 := by
      field_simp
      linarith only [sq, e]
    rw [this, one_smul, sub_sub_cancel]
  · rw [hq]
    change p = q - (2 * (⟪‖p - q‖⁻¹ • (p - q), q⟫ - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2))) • ‖p - q‖⁻¹ • (p - q)
    rw [smul_smul, real_inner_smul_left, inner_sub_left]
    have : 2 * (‖p - q‖⁻¹ * (⟪p, q⟫ - ⟪q, q⟫) - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2)) * ‖p - q‖⁻¹ = -1 := by
      field_simp
      linarith only [sq, e]
    rw [this]; module
  · have h1 : ‖q - r‖ = ‖p - r‖ := by
      have := g.dist_map p r
      rwa [hr, hp, dist_eq_norm, dist_eq_norm] at this
    have h2 : ⟪q - r, q - r⟫ = ⟪p - r, p - r⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1]
    simp only [inner_sub_left, inner_sub_right] at h2
    rw [real_inner_comm q r, real_inner_comm p r] at h2
    rw [hr]
    change r = r - (2 * (⟪‖p - q‖⁻¹ • (p - q), r⟫ - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2))) • ‖p - q‖⁻¹ • (p - q)
    have : ⟪‖p - q‖⁻¹ • (p - q), r⟫ - ‖p - q‖⁻¹ * ((⟪p, p⟫ - ⟪q, q⟫) / 2) = 0 := by
      rw [real_inner_smul_left, inner_sub_left]
      linear_combination ‖p - q‖⁻¹ / 2 * h2
    rw [this, mul_zero, zero_smul, sub_zero]

/-- The symmetries of an octahedron with a cap. -/
theorem symmetries_of_faces (H : ∀ f ∈ ofs, Face x f) (hinj : Function.Injective x) :
    {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ univ.image x, g v ∈ univ.image x}.encard ≤ 6 ∧
    ∀ g : ℝ³ → ℝ³, Isometry g → (∀ w ∈ univ.image x, g w ∈ univ.image x) → g (x 6) = x 6 ∧
      ((∀ y, g (g (g y)) = y) ∨ ∃ (n : ℝ³) (c : ℝ), ‖n‖ = 1 ∧ ∀ y, g y = y - (2 * (⟪n, y⟫ - c)) • n) := by
  have P : ∀ g : ℝ³ → ℝ³, Isometry g → (∀ w ∈ univ.image x, g w ∈ univ.image x) → ∃ G : ℝ³ →ᵃⁱ[ℝ] ℝ³, ⇑G = g ∧
      G (x 6) = x 6 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, G (x (nb i)) = x (nb (σ i)) := by
    intro g hg h
    refine ⟨hg.affineIsometryOfStrictConvexSpace, rfl, exists_perm H hinj _ fun i => ?_⟩
    obtain ⟨j, -, hj⟩ := mem_image.1 (h _ (mem_image_of_mem x (mem_univ i)))
    exact ⟨j, hj.symm⟩
  constructor
  · choose! G h1 h2 σ h3 using P
    have hi : Set.InjOn σ {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ univ.image x, g v ∈ univ.image x} := by
      rintro f ⟨f1, f2⟩ g ⟨g1, g2⟩ hfg
      have := ext_cap H (f := (G f).toAffineMap) (g := (G g).toAffineMap) ((h2 f f1 f2).trans (h2 g g1 g2).symm)
        fun i => by
          change G f _ = G g _
          rw [h3 f f1 f2, h3 g g1 g2, hfg]
      rw [← h1 f f1 f2, ← h1 g g1 g2]
      exact congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => (a : ℝ³ → ℝ³)) this
    rw [← hi.encard_image]
    refine Set.encard_le_card.trans ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  · intro g hg h
    obtain ⟨G, rfl, h6, σ, hσ⟩ := P g hg h
    refine ⟨h6, ?_⟩
    have key : ∀ σ : Equiv.Perm (Fin 3), (∀ i, σ (σ (σ i)) = i) ∨
        ∃ i j, i ≠ j ∧ σ i = j ∧ σ j = i ∧ ∀ k, k = i ∨ k = j ∨ σ k = k := by decide
    rcases key σ with hs | ⟨i, j, hij, si, sj, hk⟩
    · left
      have := ext_cap H (f := (G.toAffineMap.comp G.toAffineMap).comp G.toAffineMap) (g := AffineMap.id ℝ ℝ³)
        (by change G (G (G (x 6))) = x 6; rw [h6, h6, h6])
        fun i => by change G (G (G (x (nb i)))) = x (nb i); rw [hσ, hσ, hσ, hs]
      exact fun y => congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => a y) this
    · right
      have hne : x (nb i) ≠ x (nb j) := hinj.ne (nb_injective.ne hij)
      obtain ⟨n, c, hn, e1, e2, e3⟩ := exists_mirror G hne (by rw [hσ, si]) (by rw [hσ, sj])
      have := ext_cap H (f := G.toAffineMap) (g := mirror n c) (e3 _ h6) fun k => by
        rcases hk k with rfl | rfl | h
        exacts [e1, e2, e3 _ (by rw [hσ, h])]
      exact ⟨n, c, hn, fun y => congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => a y) this⟩

theorem _root_.MinimalityExtra.sevenVertexNopertSymmetries : MinimalityExtra.SevenVertexNopertSymmetries := by
  intro V hcard hsol hL
  by_cases hne : ∃ g : ℝ³ → ℝ³, Isometry g ∧ (∀ v ∈ V, g v ∈ V) ∧ ∃ v ∈ V, g v ≠ v
  · obtain ⟨g, hg, h1, h2⟩ := hne
    obtain ⟨x, hinj, rfl, H⟩ := symmetricSevenVertexNopertIsCappedOctahedron V hg.affineIsometryOfStrictConvexSpace hcard
      hsol hL h1 h2
    obtain ⟨h3, h4⟩ := symmetries_of_faces H hinj
    exact ⟨h3, x 6, mem_image_of_mem x (mem_univ _), h4⟩
  · push Not at hne
    -- only the identity is left
    have hid : ∀ g : ℝ³ → ℝ³, Isometry g → (∀ v ∈ V, g v ∈ V) → g = id := by
      intro g hg h
      have := AffineMap.ext_on (interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hsol)
        (f := hg.affineIsometryOfStrictConvexSpace.toAffineMap) (g := AffineMap.id ℝ ℝ³) fun v hv => hne g hg h v hv
      exact congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => (a : ℝ³ → ℝ³)) this
    obtain ⟨v, hv⟩ : V.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hsol
    refine ⟨le_trans (Set.encard_le_one_iff.2 ?_) (by norm_num), v, hv, fun g hg h => ?_⟩
    · rintro f g ⟨f1, f2⟩ ⟨g1, g2⟩
      rw [hid f f1 f2, hid g g1 g2]
    · rw [hid g hg h]
      exact ⟨rfl, Or.inl fun _ => rfl⟩

/-! ### The Septopert -/

/-- The permutation `σ` of the three coordinates. -/
noncomputable def permute (σ : Equiv.Perm (Fin 3)) (y : ℝ³) : ℝ³ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ y

theorem permute_apply (σ : Equiv.Perm (Fin 3)) (y : ℝ³) (i : Fin 3) : permute σ y i = y (σ.symm i) := by
  simp [permute, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem _root_.MinimalityExtra.septopertHasSixSymmetries : MinimalityExtra.SeptopertHasSixSymmetries := by
  have hx : (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3],
      !₂[7, 7, 7]] : Fin 7 → ℝ³) = Simplicial.ofInt (Simplicial.sample 4) := by
    funext i; ext j
    fin_cases i <;> fin_cases j <;> simp [Simplicial.ofInt, Simplicial.sample]
  unfold MinimalityExtra.SeptopertHasSixSymmetries
  rw [hx]
  have co : ∀ i k, Simplicial.ofInt (Simplicial.sample 4) i k = (Simplicial.sample 4 i k : ℝ) := by
    intro i k; fin_cases k <;> rfl
  have hinj : Function.Injective (Simplicial.ofInt (Simplicial.sample 4)) := by
    have key : ∀ i j : Fin 7, (∀ k, Simplicial.sample 4 i k = Simplicial.sample 4 j k) → i = j := by decide
    refine fun i j h => key i j fun k => ?_
    have := congrArg (fun y : ℝ³ => y k) h
    simp only [co] at this
    exact_mod_cast this
  have hc : IsCappedOctahedron (univ.image (Simplicial.ofInt (Simplicial.sample 4))) := by
    have := Simplicial.HasType.hasFaces (Or.inl (Simplicial.orientedFaces_sample 4)) hinj
    unfold IsCappedOctahedron; convert this using 1; decide
  refine le_antisymm ?_ ?_
  · obtain ⟨x, h1, h2, H⟩ := hc
    rw [← h2]
    exact (symmetries_of_faces H h1).1
  · have pinj : Function.Injective permute := by
      intro σ τ h
      have key : ∀ σ τ : Equiv.Perm (Fin 3), (∀ i, σ.symm i = τ.symm i) → σ = τ := by decide
      refine key σ τ fun i => ?_
      have h' := congrArg (fun y : ℝ³ => y i) (congrFun h (WithLp.toLp 2 fun i => ((i : ℕ) : ℝ)))
      simp only [permute_apply] at h'
      exact Fin.ext (by exact_mod_cast h')
    have hr : (Set.range permute).encard = 6 := by
      rw [← Set.image_univ, pinj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_perm]
      norm_num [Nat.factorial]
    rw [← hr]
    refine Set.encard_le_encard ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).isometry, fun v hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have key : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, Simplicial.sample 4 j k = Simplicial.sample 4 i (σ.symm k) := by
      decide
    obtain ⟨j, hj⟩ := key σ i
    refine mem_image.2 ⟨j, mem_univ _, ?_⟩
    ext k
    rw [permute_apply, co, co, hj]

end MinimalityExtra.SevenVertexSymmetries

end
