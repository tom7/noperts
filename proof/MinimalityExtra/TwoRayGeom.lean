module

public import MinimalityExtra.TwoRayTest
public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Geometric connection and `FreeCorners` continuation for the two-ray test (Task 33, part 3)

Connects the abstract two-ray elimination theorem (`MinimalityExtra.TwoRayTest`)
to 3D contact rows at a crossing with one collapsed edge, and proves the
`FreeCorners` continuation corollary:

1. `contactRow`: the linear form `(ω, τ) ↦ ⟪m, cross ω x + τ⟫`.
2. `contactRow_add_smul_dir`: translating `τ` along the view direction `u`
   leaves every screen-plane contact row (`⟪m, u⟫ = 0`) unchanged — justifying
   dropping one nonzero coordinate of `u` when solving the 5D cone.
3. `contactRow_lift`: linearity of `contactRow` along the segment
   `x(t) = (1 - t) • x₀ + t • x₁`.
4. `interior_lift_motion_iff_two_ray`: given endpoint failures at `t = 0` and
   `t = 1`, a strict interior-lift motion exists if and only if one of the two
   slope assignments has a motion with `fixed > 0`, `a, b, c, d > 0`, and `Q > 0`.
5. `crossing_two_ray_certified`: combines (4) with `two_ray_pair_bound` for a
   supplied finite generating set of the weak cone.
6. `crossing_tilt_face_signs`: for `u_ε = u + ε • cross ω u` (`ε > 0`) at a
   crossing of face normals `n₁, n₂` (`⟪n₁, u⟫ = ⟪n₂, u⟫ = 0`), the two
   vanishing face inner products scale as `ε * ⟪nᵢ, cross ω u⟫`, so opposite
   signs of `⟪nᵢ, cross ω u⟫` put the tilted view strictly into a `3|4` cell.
7. `interior_lift_hasInwardMotion` / `interior_lift_isLocallyRupert`: direct
   corollary of `Minimality.FreeCorners.hasInwardMotion_of_subset` concluding
   local Rupert from a `TiltCert` on a shadow-covering subset (allowing an
   adjoined interior lift in the original hull).
-/

open scoped RealInnerProductSpace
open Minimality Minimality.EdgeShadow MinimalityExtra.TwoRayTest

namespace MinimalityExtra.TwoRayGeom

/-- The linearized inward contact slack at point `x` with screen normal `m`,
as a linear map on motions `y = (ω, τ) : ℝ³ × ℝ³`. -/
noncomputable def contactRow (x m : ℝ³) : (ℝ³ × ℝ³) →ₗ[ℝ] ℝ where
  toFun y := ⟪m, cross y.1 x + y.2⟫
  map_add' y z := by
    have hcr : cross (y.1 + z.1) x = cross y.1 x + cross z.1 x := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    simp only [Prod.fst_add, Prod.snd_add, hcr]
    rw [show cross y.1 x + cross z.1 x + (y.2 + z.2) =
        (cross y.1 x + y.2) + (cross z.1 x + z.2) by abel, inner_add_right]
  map_smul' r y := by
    have hcr : cross (r • y.1) x = r • cross y.1 x := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    simp only [Prod.smul_fst, Prod.smul_snd, hcr, ← smul_add,
      real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem contactRow_apply (x m : ℝ³) (y : ℝ³ × ℝ³) :
    contactRow x m y = ⟪m, cross y.1 x + y.2⟫ := rfl

/-- **Common-kernel invariance:** adding any multiple of the view direction `u`
to the translation `τ` leaves every screen-plane contact row (`⟪m, u⟫ = 0`)
unchanged. -/
theorem contactRow_add_smul_dir {x m u : ℝ³} (hmu : ⟪m, u⟫ = 0)
    (ω τ : ℝ³) (s : ℝ) :
    contactRow x m (ω, τ + s • u) = contactRow x m (ω, τ) := by
  simp only [contactRow_apply]
  rw [show cross ω x + (τ + s • u) = (cross ω x + τ) + s • u by abel,
      inner_add_right, real_inner_smul_right, hmu, mul_zero, add_zero]

/-- **Affine dependence on the lift parameter `t`:** -/
theorem contactRow_lift (x₀ x₁ m : ℝ³) (t : ℝ) (y : ℝ³ × ℝ³) :
    contactRow ((1 - t) • x₀ + t • x₁) m y =
      (1 - t) * contactRow x₀ m y + t * contactRow x₁ m y := by
  have hcr : cross y.1 ((1 - t) • x₀ + t • x₁) =
      (1 - t) • cross y.1 x₀ + t • cross y.1 x₁ := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  simp only [contactRow_apply, hcr]
  rw [show (1 - t) • cross y.1 x₀ + t • cross y.1 x₁ + y.2 =
      (1 - t) • (cross y.1 x₀ + y.2) + t • (cross y.1 x₁ + y.2) by
        ext i; simp; ring,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Helper: rewrite an affine slack `f₀ + (f₁ - f₀) * t` as `f₁ - (1 - t) * (f₁ - f₀)`. -/
private theorem affine_inc (f₀ f₁ t : ℝ) :
    (1 - t) * f₀ + t * f₁ = f₁ - (1 - t) * (f₁ - f₀) := by ring

/-- Helper: rewrite an affine slack `g₀ + (g₁ - g₀) * t` as `g₀ - t * (g₀ - g₁)`. -/
private theorem affine_dec (g₀ g₁ t : ℝ) :
    (1 - t) * g₀ + t * g₁ = g₀ - t * (g₀ - g₁) := by ring

/-- **Physical two-ray equivalence (Task 33, part 3):**
At a crossing where two contact rows vary along the lift segment
`x(t) = (1 - t) • x₀ + t • x₁` (`t ∈ [0, 1]`) with inward normals `m₁, m₂`,
suppose neither endpoint `t = 0` nor `t = 1` admits a strict motion. Then there
exists an interior lift `t ∈ (0, 1)` and a motion `y = (ω, τ)` strictly
satisfying all fixed rows and both changing rows **if and only if** one of the
two slope orders satisfies `a, b, c, d > 0` and `0 < Qval a b c d` along with
all fixed rows strictly positive. -/
theorem interior_lift_motion_iff_two_ray {κ : Type*}
    (fixed : κ → (ℝ³ × ℝ³) →ₗ[ℝ] ℝ)
    (x₀ x₁ m₁ m₂ : ℝ³)
    (hfail0 : ∀ y, (∀ k, 0 < fixed k y) →
      ¬ (0 < contactRow x₀ m₁ y ∧ 0 < contactRow x₀ m₂ y))
    (hfail1 : ∀ y, (∀ k, 0 < fixed k y) →
      ¬ (0 < contactRow x₁ m₁ y ∧ 0 < contactRow x₁ m₂ y)) :
    (∃ (y : ℝ³ × ℝ³) (t : ℝ), 0 < t ∧ t < 1 ∧
      (∀ k, 0 < fixed k y) ∧
      0 < contactRow ((1 - t) • x₀ + t • x₁) m₁ y ∧
      0 < contactRow ((1 - t) • x₀ + t • x₁) m₂ y) ↔
    ∃ y : ℝ³ × ℝ³, (∀ k, 0 < fixed k y) ∧
      ((let f0 := contactRow x₀ m₁ y; let f1 := contactRow x₁ m₁ y
        let g0 := contactRow x₀ m₂ y; let g1 := contactRow x₁ m₂ y
        0 < f1 - f0 ∧ 0 < g0 - g1 ∧ 0 < f1 ∧ 0 < g0 ∧
        0 < Qval (f1 - f0) (g0 - g1) f1 g0) ∨
       (let f0 := contactRow x₀ m₂ y; let f1 := contactRow x₁ m₂ y
        let g0 := contactRow x₀ m₁ y; let g1 := contactRow x₁ m₁ y
        0 < f1 - f0 ∧ 0 < g0 - g1 ∧ 0 < f1 ∧ 0 < g0 ∧
        0 < Qval (f1 - f0) (g0 - g1) f1 g0)) := by
  constructor
  · rintro ⟨y, t, ht0, ht1, hfix, h1, h2⟩
    refine ⟨y, hfix, ?_⟩
    rw [contactRow_lift] at h1 h2
    set f0 := contactRow x₀ m₁ y
    set f1 := contactRow x₁ m₁ y
    set g0 := contactRow x₀ m₂ y
    set g1 := contactRow x₁ m₂ y
    have hf' : 0 < f0 + (f1 - f0) * t := by linarith
    have hg' : 0 < g0 + (g1 - g0) * t := by linarith
    have hfail1' : ¬ (0 < f0 + (f1 - f0) ∧ 0 < g0 + (g1 - g0)) := by
      rw [show f0 + (f1 - f0) = f1 by ring, show g0 + (g1 - g0) = g1 by ring]
      exact hfail1 y hfix
    have hneg := interior_lift_requires_opposite_slopes ht0 ht1
      (hfail0 y hfix) hfail1' hf' hg'
    rcases lt_or_gt_of_ne (by intro h; simp [h] at hneg : f1 - f0 ≠ 0) with hfn | hfp
    · -- f decreasing, g increasing -> second order (m₂ increasing, m₁ decreasing)
      have hgp : 0 < g1 - g0 := by nlinarith
      have hfn' : 0 < f0 - f1 := by linarith
      have hg1_pos : 0 < g1 := by nlinarith
      have hf0_pos : 0 < f0 := by nlinarith
      right
      refine ⟨hgp, hfn', hg1_pos, hf0_pos, ?_⟩
      refine (exists_interior_lift_iff_Q_pos hgp hfn' hg1_pos hf0_pos).mp
        ⟨t, ht0, ht1, ?_, ?_⟩
      · rw [← affine_inc g0 g1 t]; exact h2
      · rw [← affine_dec f0 f1 t]; exact h1
    · -- f increasing, g decreasing -> first order
      have hgn : 0 < g0 - g1 := by nlinarith
      have hf1_pos : 0 < f1 := by nlinarith
      have hg0_pos : 0 < g0 := by nlinarith
      left
      refine ⟨hfp, hgn, hf1_pos, hg0_pos, ?_⟩
      refine (exists_interior_lift_iff_Q_pos hfp hgn hf1_pos hg0_pos).mp
        ⟨t, ht0, ht1, ?_, ?_⟩
      · rw [← affine_inc f0 f1 t]; exact h1
      · rw [← affine_dec g0 g1 t]; exact h2
  · rintro ⟨y, hfix, ⟨ha, hb, hc, hd, hQ⟩ | ⟨ha, hb, hc, hd, hQ⟩⟩
    · obtain ⟨t, ht0, ht1, hF, hG⟩ :=
        (exists_interior_lift_iff_Q_pos ha hb hc hd).mpr hQ
      refine ⟨y, t, ht0, ht1, hfix, ?_, ?_⟩
      · rw [contactRow_lift, affine_inc]; exact hF
      · rw [contactRow_lift, affine_dec]; exact hG
    · obtain ⟨t, ht0, ht1, hF, hG⟩ :=
        (exists_interior_lift_iff_Q_pos ha hb hc hd).mpr hQ
      refine ⟨y, t, ht0, ht1, hfix, ?_, ?_⟩
      · rw [contactRow_lift, affine_dec]; exact hG
      · rw [contactRow_lift, affine_inc]; exact hF

/-- **Certified cone-generator test for one slope order:**
If a finite family of cone generators `g : ι → ℝ³ × ℝ³` satisfies the weak
inequalities `a, b, c, d, fixed ≥ 0` and contains a strictly feasible
combination `w_int`, then the two-ray pair test on `g` is exact for all
nonnegative combinations of `g`. -/
theorem crossing_two_ray_certified {ι κ : Type*} [Fintype ι] [Fintype κ]
    (fixed : κ → (ℝ³ × ℝ³) →ₗ[ℝ] ℝ)
    (x₀ x₁ m_inc m_dec : ℝ³)
    (g : ι → ℝ³ × ℝ³)
    (hg_a : ∀ i, 0 ≤ (contactRow x₁ m_inc - contactRow x₀ m_inc) (g i))
    (hg_b : ∀ i, 0 ≤ (contactRow x₀ m_dec - contactRow x₁ m_dec) (g i))
    (hg_c : ∀ i, 0 ≤ contactRow x₁ m_inc (g i))
    (hg_d : ∀ i, 0 ≤ contactRow x₀ m_dec (g i))
    (hg_r : ∀ i k, 0 ≤ fixed k (g i))
    (w_int : ι → ℝ) (hw_int : ∀ i, 0 ≤ w_int i)
    (hi_a : 0 < (contactRow x₁ m_inc - contactRow x₀ m_inc) (∑ i, w_int i • g i))
    (hi_b : 0 < (contactRow x₀ m_dec - contactRow x₁ m_dec) (∑ i, w_int i • g i))
    (hi_c : 0 < contactRow x₁ m_inc (∑ i, w_int i • g i))
    (hi_d : 0 < contactRow x₀ m_dec (∑ i, w_int i • g i))
    (hi_r : ∀ k, 0 < fixed k (∑ i, w_int i • g i)) :
    let a := contactRow x₁ m_inc - contactRow x₀ m_inc
    let b := contactRow x₀ m_dec - contactRow x₁ m_dec
    let c := contactRow x₁ m_inc
    let d := contactRow x₀ m_dec
    (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      let Y := ∑ i, w i • g i
      0 < a Y ∧ 0 < b Y ∧ 0 < c Y ∧ 0 < d Y ∧ (∀ k, 0 < fixed k Y) ∧
      0 < Qval (a Y) (b Y) (c Y) (d Y)) ↔
    (∃ i : ι, 0 < Qval (a (g i)) (b (g i)) (c (g i)) (d (g i))) ∨
    (∃ (i j : ι) (s : ℝ), 0 ≤ s ∧
      0 < Qval (a (g i + s • g j)) (b (g i + s • g j))
               (c (g i + s • g j)) (d (g i + s • g j))) :=
  two_ray_pair_bound
    (contactRow x₁ m_inc - contactRow x₀ m_inc)
    (contactRow x₀ m_dec - contactRow x₁ m_dec)
    (contactRow x₁ m_inc)
    (contactRow x₀ m_dec)
    fixed g hg_a hg_b hg_c hg_d hg_r w_int hw_int hi_a hi_b hi_c hi_d hi_r

/-- **Tilted face-sign identity at a crossing (Task 33, part 3):**
At a crossing of two faces with normals `n₁, n₂` orthogonal to the view `u`,
perturbing `u` to `u_ε = u + ε • cross ω u` gives inner products
`⟪nᵢ, u_ε⟫ = ε * ⟪nᵢ, cross ω u⟫`. For `ε > 0`, opposite signs of
`⟪n₁, cross ω u⟫` and `⟪n₂, cross ω u⟫` place `u_ε` strictly in a `3|4` cell
with opposite signs on the two vanishing faces. -/
theorem crossing_tilt_face_signs {n₁ n₂ u ω : ℝ³} {ε : ℝ}
    (h1 : ⟪n₁, u⟫ = 0) (h2 : ⟪n₂, u⟫ = 0) (hε : 0 < ε)
    (hopp : ⟪n₁, cross ω u⟫ * ⟪n₂, cross ω u⟫ < 0) :
    ⟪n₁, u + ε • cross ω u⟫ = ε * ⟪n₁, cross ω u⟫ ∧
    ⟪n₂, u + ε • cross ω u⟫ = ε * ⟪n₂, cross ω u⟫ ∧
    ⟪n₁, u + ε • cross ω u⟫ * ⟪n₂, u + ε • cross ω u⟫ < 0 := by
  have e1 : ⟪n₁, u + ε • cross ω u⟫ = ε * ⟪n₁, cross ω u⟫ := by
    rw [inner_add_right, real_inner_smul_right, h1, zero_add]
  have e2 : ⟪n₂, u + ε • cross ω u⟫ = ε * ⟪n₂, cross ω u⟫ := by
    rw [inner_add_right, real_inner_smul_right, h2, zero_add]
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2]
  have : (ε * ⟪n₁, cross ω u⟫) * (ε * ⟪n₂, cross ω u⟫) =
      ε ^ 2 * (⟪n₁, cross ω u⟫ * ⟪n₂, cross ω u⟫) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (pow_pos hε 2) hopp

/-- **Continuation corollary via `FreeCorners` (Task 33, part 3):**
Given a solid vertex set `V` and a subset `W ⊆ V` whose convex hull covers
every shadow fiber of `V` along `u` (in particular, allowing an interior lift
point `x_t ∈ convexHull V` to be adjoined to `W`), any motion `(ω, τ)` giving
a `TiltCert` at every point of `W` implies `HasInwardMotion V` and hence
`IsLocallyRupert V`. -/
theorem interior_lift_isLocallyRupert {V W : Finset ℝ³} {u ω τ : ℝ³}
    (hWV : W ⊆ V) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hcert : ∀ x ∈ W, Minimality.TiltCert W u ω τ x) :
    IsLocallyRupert V :=
  (Minimality.FreeCorners.hasInwardMotion_of_subset hWV hW hsh hcert).isLocallyRupert

/-- **Adjoining an interior lift without changing the convex hull (Task 33):**
Unlike `interior_lift_isLocallyRupert`, this theorem does **not** require `W ⊆ V`:
it only requires `(W : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³)` (so a computed interior
lift `x_t = (1 - t) • x₀ + t • x₁` on an edge of `V` can be adjoined directly to `W`). -/
theorem interior_lift_isLocallyRupert_of_mem_hull {V W : Finset ℝ³} {u ω τ : ℝ³}
    (hWV : (W : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³)) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hcert : ∀ x ∈ W, Minimality.TiltCert W u ω τ x) :
    IsLocallyRupert V := by
  classical
  have hhull : convexHull ℝ (↑(V ∪ W) : Set ℝ³) = convexHull ℝ (V : Set ℝ³) := by
    rw [Finset.coe_union]
    exact Set.Subset.antisymm
      (convexHull_min (Set.union_subset (subset_convexHull ℝ _) hWV) (convex_convexHull ℝ _))
      (convexHull_mono Set.subset_union_left)
  have hsh' : ∀ v ∈ V ∪ W, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hsh v h
    · exact ⟨0, by simpa using subset_convexHull ℝ (W : Set ℝ³) h⟩
  have hloc : IsLocallyRupert (V ∪ W) :=
    (Minimality.FreeCorners.hasInwardMotion_of_subset
      Finset.subset_union_right hW hsh' hcert).isLocallyRupert
  simpa only [IsLocallyRupert, ← Finset.coe_union, hhull] using hloc

/-- **Specific nearby `3|4` cell identification (Task 33):**
At a crossing of faces `i₁, i₂` (`⟪n i₁, u⟫ = ⟪n i₂, u⟫ = 0`) where all other
faces have strict nonzero sign (`∀ k, k ≠ i₁ → k ≠ i₂ → ⟪n k, u⟫ ≠ 0`) and
the tilt satisfies `⟪n i₁, cross ω u⟫ * ⟪n i₂, cross ω u⟫ < 0`, there exists
`ε₀ > 0` such that for every `0 < ε < ε₀`, the tilted view
`u_ε = u + ε • cross ω u`:
1. preserves the exact sign of every face `k ∉ {i₁, i₂}`, and
2. assigns strictly opposite nonzero signs to `i₁` and `i₂`. -/
theorem crossing_tilt_nearby_cell_signs {ι : Type*} [Fintype ι]
    (n : ι → ℝ³) (i₁ i₂ : ι) (u ω : ℝ³)
    (h1 : ⟪n i₁, u⟫ = 0) (h2 : ⟪n i₂, u⟫ = 0)
    (hother : ∀ k, k ≠ i₁ → k ≠ i₂ → ⟪n k, u⟫ ≠ 0)
    (hopp : ⟪n i₁, cross ω u⟫ * ⟪n i₂, cross ω u⟫ < 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ⟪n i₁, u + ε • cross ω u⟫ = ε * ⟪n i₁, cross ω u⟫ ∧
      ⟪n i₂, u + ε • cross ω u⟫ = ε * ⟪n i₂, cross ω u⟫ ∧
      ⟪n i₁, u + ε • cross ω u⟫ * ⟪n i₂, u + ε • cross ω u⟫ < 0 ∧
      ∀ k, k ≠ i₁ → k ≠ i₂ → 0 < ⟪n k, u⟫ * ⟪n k, u + ε • cross ω u⟫ := by
  classical
  have hex : ∀ k : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      k ≠ i₁ → k ≠ i₂ → 0 < ⟪n k, u⟫ * ⟪n k, u + t • cross ω u⟫ := by
    intro k
    by_cases hk : k ≠ i₁ ∧ k ≠ i₂
    · have hnz : ⟪n k, u⟫ ≠ 0 := hother k hk.1 hk.2
      have hsq : 0 < ⟪n k, u⟫ ^ 2 := by positivity
      let B := |⟪n k, u⟫ * ⟪n k, cross ω u⟫| + 1
      have hB : 0 < B := by positivity
      refine ⟨⟪n k, u⟫ ^ 2 / B, div_pos hsq hB, fun t ht0 ht _ _ => ?_⟩
      rw [inner_add_right, real_inner_smul_right]
      have hmul : t * B < ⟪n k, u⟫ ^ 2 := (lt_div_iff₀ hB).mp ht
      have hneg : -B ≤ ⟪n k, u⟫ * ⟪n k, cross ω u⟫ := by
        have := neg_abs_le (⟪n k, u⟫ * ⟪n k, cross ω u⟫)
        dsimp only [B]; linarith
      nlinarith
    · exact ⟨1, one_pos, fun _ _ _ h₁ h₂ => (hk ⟨h₁, h₂⟩).elim⟩
  choose εf hε_pos hε using hex
  have hε₀ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ k, ε₀ ≤ εf k := by
    by_cases hne : Nonempty ι
    · let s := Finset.univ.image εf
      have hs_ne : s.Nonempty := Finset.univ_nonempty.image εf
      refine ⟨s.min' hs_ne, ?_, fun k =>
        Finset.min'_le s (εf k) (Finset.mem_image_of_mem εf (Finset.mem_univ k))⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
      rw [← hk]; exact hε_pos k
    · exact ⟨1, one_pos, fun k => (hne ⟨k⟩).elim⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hε₀
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hεlt => ?_⟩
  obtain ⟨e1, e2, ho⟩ := crossing_tilt_face_signs h1 h2 hε0 hopp
  exact ⟨e1, e2, ho, fun k hk1 hk2 => hε k ε hε0 (lt_of_lt_of_le hεlt (hε₀_le k)) hk1 hk2⟩

/-- **Combined cell-identification + `IsLocallyRupert` theorem (Task 33):**
If a crossing of faces `i₁, i₂` (`⟪n i₁, u⟫ = ⟪n i₂, u⟫ = 0`, all other faces
strictly nonzero at `u`) has a tilt motion `(ω, τ)` with opposite face-tilt
signs `⟪n i₁, cross ω u⟫ * ⟪n i₂, cross ω u⟫ < 0`, AND a shadow-covering
subset `W ⊆ convexHull V` (allowing an adjoined interior lift) carries a
`TiltCert` under `(ω, τ)` at `u`, then:
1. `V` is locally Rupert (`IsLocallyRupert V`), and
2. for all sufficiently small `ε > 0`, the tilted view `u_ε = u + ε • cross ω u`
   lies strictly inside the specific `3|4` cell determined by the sign of
   `⟪n k, u⟫` on `k ∉ {i₁, i₂}` and the opposite signs of `⟪n i₁, cross ω u⟫`
   and `⟪n i₂, cross ω u⟫`. -/
theorem crossing_tilt_cell_and_isLocallyRupert
    {ι : Type*} [Fintype ι]
    (n : ι → ℝ³) (i₁ i₂ : ι)
    {V W : Finset ℝ³} {u ω τ : ℝ³}
    (h1 : ⟪n i₁, u⟫ = 0) (h2 : ⟪n i₂, u⟫ = 0)
    (hother : ∀ k, k ≠ i₁ → k ≠ i₂ → ⟪n k, u⟫ ≠ 0)
    (hopp : ⟪n i₁, cross ω u⟫ * ⟪n i₂, cross ω u⟫ < 0)
    (hWV : (W : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³)) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hcert : ∀ x ∈ W, Minimality.TiltCert W u ω τ x) :
    IsLocallyRupert V ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ⟪n i₁, u + ε • cross ω u⟫ = ε * ⟪n i₁, cross ω u⟫ ∧
      ⟪n i₂, u + ε • cross ω u⟫ = ε * ⟪n i₂, cross ω u⟫ ∧
      ⟪n i₁, u + ε • cross ω u⟫ * ⟪n i₂, u + ε • cross ω u⟫ < 0 ∧
      ∀ k, k ≠ i₁ → k ≠ i₂ → 0 < ⟪n k, u⟫ * ⟪n k, u + ε • cross ω u⟫ :=
  ⟨interior_lift_isLocallyRupert_of_mem_hull hWV hW hsh hcert,
   crossing_tilt_nearby_cell_signs n i₁ i₂ u ω h1 h2 hother hopp⟩

end MinimalityExtra.TwoRayGeom
