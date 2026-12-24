module

public import MinimalityExtra
public import MinimalityExtra.LocallyRupert
public import Minimality.Crossing
public import Minimality.FewVertices
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Triangular shadows

A solid with a triangular shadow is locally Rupert (`triangularShadowIsLocallyRupert`).

Let `a`, `b`, `c` be three vertices such that `ab`, `bc`, `ca` are edges. The shadow along `u` is the triangle
`abc` when `u` lies in a supporting plane at each of the three edges, that is, when the normals of
the three planes have determinant 0 (`hasTriangularShadow_of_planes`). The normal of a supporting
plane at `ab` is a positive combination of the normals of the two faces at `ab`. The determinant is
linear in each normal. So if it takes both signs on the eight choices of one face at each edge, it
has a zero (`exists_between_det3_eq_zero`).
-/

open scoped RealInnerProductSpace
open Finset
open MinimalityExtra (HasTriangularShadow IsTetrahedronChain)

namespace Minimality.TriangularShadow

/-- A combination of the points of `W` with positive weights is in the relative interior of the
convex hull. -/
theorem mem_intrinsicInterior_of_pos_weights (W : Finset ℝ³) (μ : ℝ³ → ℝ) (hμ : ∀ w ∈ W, 0 < μ w)
    (h1 : ∑ w ∈ W, μ w = 1) :
    ∑ w ∈ W, μ w • w ∈ intrinsicInterior ℝ (convexHull ℝ (W : Set ℝ³)) := by
  classical
  have hW : W.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at h1
  have hconv := convex_convexHull ℝ (W : Set ℝ³)
  obtain ⟨y, hy⟩ := (intrinsicInterior_nonempty hconv).2 (hW.to_set.convexHull)
  obtain ⟨ρ, hρ, hρ1, hρy⟩ := mem_convexHull'.1 (intrinsicInterior_subset hy)
  obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image W μ hW
  set ε := μ w₀ with hε
  have hε0 : 0 < ε := hμ _ hw₀
  have hz : ∑ w ∈ W, (μ w + ε * (μ w - ρ w)) • w ∈ convexHull ℝ (W : Set ℝ³) := by
    refine mem_convexHull'.2 ⟨_, fun w hw => ?_, ?_, rfl⟩
    · have a1 : ρ w ≤ 1 := hρ1 ▸ single_le_sum hρ hw
      have a2 := hmin w hw
      have a3 := mul_pos hε0 (hμ w hw)
      have a4 := mul_le_mul_of_nonneg_left a1 hε0.le
      linarith
    · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h1, hρ1]; ring
  refine hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
    (subset_intrinsicClosure hz) ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  rw [← hρy, smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  field_simp; ring

/-- A triangular shadow, given by explicit positive weights. -/
theorem hasTriangularShadow_of_weights {V : Finset ℝ³} {a b c u : ℝ³} (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hu : det3 (b - a) (c - a) u ≠ 0)
    (hin : ∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      v + t • u = α • a + β • b + γ • c) : HasTriangularShadow V := by
  classical
  have hn : cross (b - a) (c - a) ≠ 0 := fun h0 => hu (by simp [det3, h0])
  have hab : a ≠ b := by rintro rfl; exact hu (by simp [det3_expand])
  have hac : a ≠ c := by rintro rfl; exact hu (by simp [det3_expand])
  have hbc : b ≠ c := by
    rintro rfl; exact hu (by simp only [det3_expand]; ring)
  refine ⟨a, ha, b, hb, c, hc, u, affineIndependent_of_cross_ne_zero hn, fun hdir => hu ?_,
    fun v hv va vb vc => ?_⟩
  · have hle : vectorSpan ℝ ({a, b, c} : Set ℝ³) ≤ (ℝ ∙ cross (b - a) (c - a))ᗮ := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a _), Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      change det3 (b - a) (c - a) (v - a) = 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> simp only [det3_expand] <;> simp <;> ring
    rw [direction_affineSpan] at hdir
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hdir)
  · obtain ⟨t, α, β, γ, hα, hβ, hγ, h1, e⟩ := hin v hv va vb vc
    refine ⟨t, ?_⟩
    have key := mem_intrinsicInterior_of_pos_weights {a, b, c}
      (fun w => if w = a then α else if w = b then β else γ)
      (fun w _ => by split_ifs <;> assumption)
      (by rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
          simp [hab.symm, hac.symm, hbc.symm, ← add_assoc, h1])
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton] at key
    simpa [hab.symm, hac.symm, hbc.symm, ← add_assoc, e] using key

/-- A solid with a triangular shadow has a strictly inward first-order motion. -/
theorem _root_.MinimalityExtra.HasTriangularShadow.hasInwardMotion {V : Finset ℝ³} (h : HasTriangularShadow V) :
    HasInwardMotion V := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, u, hai, hu, hin⟩ := h
  have hco : (({a, b, c} : Finset ℝ³) : Set ℝ³) = {a, b, c} := by simp
  refine hasInwardMotion_of_admissibleViews_nonempty V {a, b, c} ?_ ?_ ⟨u, by rwa [hco], ?_⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rw [hco]; exact affineIndependent_iff_not_collinear_set.1 hai
  · intro v hv hvW
    simp only [mem_insert, mem_singleton, not_or] at hvW
    rw [hco]; exact hin v hv hvW.1 hvW.2.1 hvW.2.2

theorem _root_.MinimalityExtra.triangularShadowIsLocallyRupert : MinimalityExtra.TriangularShadowIsLocallyRupert := fun _ h =>
  MinimalityExtra.isLocallyRupert_of_hasInwardMotion h.hasInwardMotion

/-! ### Three planes through one direction -/

/-- The determinant of three normals does not change under a cyclic shift. -/
theorem det3_cyclic (p q r : ℝ³) : det3 p q r = det3 q r p := by
  simp only [det3_expand]; ring

/-- `n` is a positive combination of `P false` and `P true`, as far as inner products can tell. -/
def Between (P : Bool → ℝ³) (n : ℝ³) : Prop :=
  ∀ v, ((∀ i, ⟪P i, v⟫ = 0) → ⟪n, v⟫ = 0) ∧
    ((∀ i, 0 ≤ ⟪P i, v⟫) → (∃ i, 0 < ⟪P i, v⟫) → 0 < ⟪n, v⟫)

private theorem between_mix (P : Bool → ℝ³) (i i' : Bool) {ε τ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) :
    Between P ((1 - τ) • (P i + ε • P (!i)) + τ • (P i' + ε • P (!i'))) := by
  have key : ∀ v, (∀ i, 0 ≤ ⟪P i, v⟫) → (∃ i, 0 < ⟪P i, v⟫) → ∀ i, 0 < ⟪P i, v⟫ + ε * ⟪P (!i), v⟫ := by
    intro v hv ⟨j, hj⟩ i
    have hi := hv i
    have hi' := mul_nonneg hε.le (hv (!i))
    rcases eq_or_ne j i with rfl | hne
    · linarith
    · have : j = !i := by cases i <;> cases j <;> simp_all
      subst this
      have := mul_pos hε hj
      linarith
  intro v
  simp only [inner_add_left, real_inner_smul_left]
  refine ⟨fun h => by simp [h], fun h hj => ?_⟩
  have k1 := key v h hj i
  have k2 := key v h hj i'
  rcases eq_or_lt_of_le h0 with rfl | hτ
  · linarith
  · have := mul_nonneg (sub_nonneg.2 h1) k1.le
    have := mul_pos hτ k2
    linarith

/-- A determinant that takes both signs at the corners has a zero inside. -/
theorem exists_between_det3_eq_zero (P Q R : Bool → ℝ³) {i j k i' j' k' : Bool}
    (hp : 0 < det3 (P i) (Q j) (R k)) (hn : det3 (P i') (Q j') (R k') < 0) :
    ∃ p q r, Between P p ∧ Between Q q ∧ Between R r ∧ det3 p q r = 0 := by
  have cont : ∀ i j k, Continuous fun ε : ℝ =>
      det3 (P i + ε • P (!i)) (Q j + ε • Q (!j)) (R k + ε • R (!k)) := by
    intro i j k
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have e1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < det3 (P i + ε • P (!i)) (Q j + ε • Q (!j)) (R k + ε • R (!k)) :=
    ((cont i j k).continuousAt.eventually_const_lt (by simpa using hp)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      det3 (P i' + ε • P (!i')) (Q j' + ε • Q (!j')) (R k' + ε • R (!k')) < 0 :=
    ((cont i' j' k').continuousAt.eventually_lt_const (by simpa using hn)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  set F : ℝ → ℝ := fun τ => det3 ((1 - τ) • (P i + ε • P (!i)) + τ • (P i' + ε • P (!i')))
    ((1 - τ) • (Q j + ε • Q (!j)) + τ • (Q j' + ε • Q (!j')))
    ((1 - τ) • (R k + ε • R (!k)) + τ • (R k' + ε • R (!k'))) with hF
  have hFc : Continuous F := by
    simp only [hF, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hF0 : 0 ≤ F 0 := by simpa [hF] using h1.le
  have hF1 : F 1 ≤ 0 := by simpa [hF] using h2.le
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc' zero_le_one hFc.continuousOn ⟨hF1, hF0⟩
  exact ⟨_, _, _, between_mix P i i' hε' hτ.1 hτ.2, between_mix Q j j' hε' hτ.1 hτ.2,
    between_mix R k k' hε' hτ.1 hτ.2, h0⟩

/-- **Three planes through one direction.** If `p`, `q`, `r` are inner normals of supporting planes of `V`
that touch it only at `ab`, `bc`, `ca`, and their determinant is 0, then `abc` is a triangular shadow. -/
theorem hasTriangularShadow_of_planes {V : Finset ℝ³} {a b c p q r : ℝ³} (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hp : ⟪p, b - a⟫ = 0)
    (hq : ⟪q, c - b⟫ = 0) (hr : ⟪r, a - c⟫ = 0) (hp' : ∀ v ∈ V, v ≠ a → v ≠ b → 0 < ⟪p, v - a⟫)
    (hq' : ∀ v ∈ V, v ≠ b → v ≠ c → 0 < ⟪q, v - b⟫)
    (hr' : ∀ v ∈ V, v ≠ c → v ≠ a → 0 < ⟪r, v - c⟫) (h0 : det3 p q r = 0) :
    HasTriangularShadow V := by
  have pc : 0 < ⟪p, c - a⟫ := hp' c hc hca hbc.symm
  have qa : 0 < ⟪q, a - b⟫ := hq' a ha hab hca.symm
  have rb : 0 < ⟪r, b - a⟫ := by
    have := hr' b hb hbc hab.symm
    simp only [inner_sub_right] at this hr ⊢
    linarith
  have ra : ⟪r, c - a⟫ = 0 := by
    simp only [inner_sub_right] at hr ⊢
    linarith
  set u := cross p r with hu
  have pu : ⟪p, u⟫ = 0 := by
    simp only [hu, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have ru : ⟪r, u⟫ = 0 := by
    simp only [hu, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have qu : ⟪q, u⟫ = 0 := by
    have : ⟪q, u⟫ = -det3 p q r := by
      rw [real_inner_comm, hu]
      change det3 p r q = _
      simp only [det3_expand]; ring
    rw [this, h0, neg_zero]
  have hD : det3 (b - a) (c - a) u ≠ 0 := by
    intro hD
    have g1 := det3_mul_det3 p r u (b - a) (c - a) u
    rw [hD, hp, pu, ra, ru, mul_zero] at g1
    have u0 : u = 0 := by
      have : ⟪p, c - a⟫ * ⟪r, b - a⟫ * ⟪u, u⟫ = 0 := by linear_combination g1
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos pc rb).ne')
    have g2 := det3_mul_det3 p r (cross (b - a) (c - a)) (b - a) (c - a) (cross (b - a) (c - a))
    have l1 : det3 p r (cross (b - a) (c - a)) = 0 := by
      change ⟪cross p r, _⟫ = 0
      rw [← hu, u0, inner_zero_left]
    have z1 : ⟪cross (b - a) (c - a), b - a⟫ = 0 := by
      change det3 _ _ _ = 0
      simp only [det3_expand]; ring
    have z2 : ⟪cross (b - a) (c - a), c - a⟫ = 0 := by
      change det3 _ _ _ = 0
      simp only [det3_expand]; ring
    rw [l1, hp, ra, z1, z2, zero_mul] at g2
    have : ⟪p, c - a⟫ * ⟪r, b - a⟫ * ⟪cross (b - a) (c - a), cross (b - a) (c - a)⟫ = 0 := by
      linear_combination g2
    have n0 := inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_pos pc rb).ne')
    -- `b - a` and `c - a` are parallel, but `p` vanishes on the first only
    have g3 : det3 (b - a) (c - a) (cross p r) = 0 := by
      change ⟪cross (b - a) (c - a), _⟫ = 0
      rw [n0, inner_zero_left]
    have g4 : det3 (b - a) (c - a) (cross p r) = ⟪p, b - a⟫ * ⟪r, c - a⟫ - ⟪p, c - a⟫ * ⟪r, b - a⟫ := by
      simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
    rw [g3, hp, ra] at g4
    have := mul_pos pc rb
    linarith
  refine hasTriangularShadow_of_weights ha hb hc hD fun v hv va vb vc => ?_
  set D := det3 (b - a) (c - a) u with hDdef
  obtain ⟨β, γ, t, e⟩ : ∃ β γ t : ℝ, v - a = β • (b - a) + γ • (c - a) + t • u := by
    refine ⟨D⁻¹ * det3 (v - a) (c - a) u, D⁻¹ * det3 (b - a) (v - a) u,
      D⁻¹ * det3 (b - a) (c - a) (v - a), ?_⟩
    have := cramer (b - a) (c - a) u (v - a)
    rw [← hDdef] at this
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← this, smul_smul, inv_mul_cancel₀ hD,
      one_smul]
  have e1 : ⟪p, v - a⟫ = γ * ⟪p, c - a⟫ := by
    rw [e]; simp only [inner_add_right, real_inner_smul_right, hp, pu]; ring
  have e2 : ⟪r, v - c⟫ = β * ⟪r, b - a⟫ := by
    have : v - c = (v - a) - (c - a) := by abel
    rw [this, inner_sub_right, ra, e]; simp only [inner_add_right, real_inner_smul_right, ra, ru]; ring
  have e3 : ⟪q, v - b⟫ = (1 - β - γ) * ⟪q, a - b⟫ := by
    have h1 : v - b = (v - a) + (a - b) := by abel
    have h2 : b - a = -(a - b) := by abel
    have h3 : c - a = (c - b) - (a - b) := by abel
    rw [h1, inner_add_right, e]
    simp only [inner_add_right, real_inner_smul_right, qu]
    rw [h3, h2, inner_sub_right, inner_neg_right, hq]; ring
  have hγ : 0 < γ := pos_of_mul_pos_left (e1 ▸ hp' v hv va vb) pc.le
  have hβ : 0 < β := pos_of_mul_pos_left (e2 ▸ hr' v hv vc va) rb.le
  have hα : 0 < 1 - β - γ := pos_of_mul_pos_left (e3 ▸ hq' v hv vb vc) qa.le
  refine ⟨-t, 1 - β - γ, β, γ, hα, hβ, hγ, by ring, ?_⟩
  linear_combination (norm := module) e

end Minimality.TriangularShadow

end
