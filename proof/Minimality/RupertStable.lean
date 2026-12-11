module

public import Minimality.ClusterLimit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Rupert Stability & Invariance (`RupertStable.lean`, HT183b/c)

General (type-independent) stability of `IsRupert`:
1. `RupertClear`: `(R₁, t, R₂)` is a passage with clearance `c` when the closed `c`-neighborhood
   of `inner_shadow` lies in `outer_shadow`.
2. `(S1) clearOfRupert`: `IsRupert V → ∃ R₁ R₂ t c, 0 < c ∧ RupertClear V R₁ R₂ t c`.
3. `(S2) rupertNear`: `RupertClear (univ.image y) R₁ R₂ t c → (∀ i, ‖x i - y i‖ < c / 2) → IsRupert (univ.image x)`.
4. `(S3) rupertOpen`: `IsRupert (univ.image y) → ∃ ρ > 0, ∀ x, (∀ i, ‖x i - y i‖ < ρ) → IsRupert (univ.image x)`.
5. `isRupert_translate` and `isRupert_smul`: `IsRupert` is invariant under translation and positive scaling.
6. Concrete satisfiability `example` for `(S2)` on the square `[-1, 1]² ⊂ ℝ³`.
-/

namespace Minimality.RupertStable

open scoped RealInnerProductSpace Matrix
open Finset

/-- A Rupert pose `(R₁, t, R₂)` of `V` with clearance `c`: the closed `c`-neighbourhood of the
inner shadow lies in the outer shadow. -/
def RupertClear (V : Finset ℝ³) (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ²) (c : ℝ) : Prop :=
  R₁ ∈ SO3 ∧ R₂ ∈ SO3 ∧ ∀ p ∈ convexHull ℝ (V : Set ℝ³), ∀ z : ℝ²,
    ‖z - (t + proj_xy (R₁.toEuclideanLin p))‖ ≤ c →
      z ∈ (fun q => proj_xy (R₂.toEuclideanLin q)) '' convexHull ℝ (V : Set ℝ³)

lemma proj_xy_continuous : Continuous (proj_xy : ℝ³ → ℝ²) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {y} hy => ?_⟩
  rw [dist_eq_norm, ← proj_xy_sub]
  exact (norm_proj_xy_le _).trans_lt hy

lemma proj_xy_add (a b : ℝ³) : proj_xy (a + b) = proj_xy a + proj_xy b := by
  ext i; fin_cases i <;> simp [proj_xy]

lemma proj_xy_smul (s : ℝ) (a : ℝ³) : proj_xy (s • a) = s • proj_xy a := by
  ext i; fin_cases i <;> simp [proj_xy]

/-- **(S1) `ClearOfRupert`:** Every Rupert passage has a positive clearance. -/
theorem clearOfRupert (V : Finset ℝ³) (h : IsRupert V) :
    ∃ R₁ R₂ t c, 0 < c ∧ RupertClear V R₁ R₂ t c := by
  obtain ⟨R₁, hR₁, t, R₂, hR₂, hsub⟩ := h
  let hull : Set ℝ³ := convexHull ℝ (V : Set ℝ³)
  let f₁ : ℝ³ → ℝ² := fun p => t + proj_xy (R₁.toEuclideanLin p)
  let f₂ : ℝ³ → ℝ² := fun q => proj_xy (R₂.toEuclideanLin q)
  have hcomp_hull : IsCompact hull := V.finite_toSet.isCompact_convexHull ℝ
  have hf₁ : Continuous f₁ :=
    continuous_const.add (proj_xy_continuous.comp (LinearMap.continuous_of_finiteDimensional _))
  have hcomp_in : IsCompact (f₁ '' hull) := hcomp_hull.image hf₁
  have hsub' : f₁ '' hull ⊆ interior (f₂ '' hull) := by
    rintro z ⟨p, hp, rfl⟩
    exact hsub ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hth⟩ := hcomp_in.exists_thickening_subset_open isOpen_interior hsub'
  refine ⟨R₁, R₂, t, r / 2, half_pos hr, hR₁, hR₂, fun p hp z hz => ?_⟩
  have hmem : z ∈ Metric.thickening r (f₁ '' hull) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨f₁ p, ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    linarith
  exact interior_subset (hth hmem)

lemma mem_convexHull_fin_image {n : ℕ} {y : Fin n → ℝ³} {p : ℝ³}
    (hp : p ∈ convexHull ℝ ((univ.image y : Finset ℝ³) : Set ℝ³)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • y i = p) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hp
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hw0 i hi
    · exact le_rfl
  · simp only [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw1
  · rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

lemma sum_smul_mem_convexHull {n : ℕ} (x : Fin n → ℝ³) {w : Fin n → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i • x i) ∈ convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, convexHull_range_eq_exists_affineCombination]
  refine ⟨univ, w, fun i _ => hw0 i, hw1, ?_⟩
  simp [Finset.affineCombination_eq_linear_combination _ _ _ hw1]

lemma norm_sum_sub_le {n : ℕ} (x y : Fin n → ℝ³) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (δ : ℝ) (hδ : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖(∑ i, w i • x i) - (∑ i, w i • y i)‖ ≤ δ := by
  have hsub : (∑ i, w i • x i) - (∑ i, w i • y i) = ∑ i, w i • (x i - y i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub]
  rw [hsub]
  calc ‖∑ i, w i • (x i - y i)‖
      ≤ ∑ i, ‖w i • (x i - y i)‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖x i - y i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
    _ ≤ ∑ i, w i * δ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hδ i) (hw0 i)
    _ = (∑ i, w i) * δ := (Finset.sum_mul _ _ _).symm
    _ = δ := by rw [hw1, one_mul]

/-- **(S2) `RupertNear`:** Moving every vertex by less than `c / 2` preserves `IsRupert`
for any clearance-`c` passage. -/
theorem rupertNear {n : ℕ} (y x : Fin n → ℝ³) (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ²) (c : ℝ)
    (hclear : RupertClear (univ.image y) R₁ R₂ t c) (hclose : ∀ i, ‖x i - y i‖ < c / 2) :
    IsRupert (univ.image x) := by
  obtain ⟨hR₁, hR₂, hcov⟩ := hclear
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨R₁, hR₁, t, R₂, hR₂, ?_⟩
    dsimp only
    rintro z ⟨p, hp, _⟩
    have hempty : (univ.image x : Finset ℝ³) = ∅ := by simp
    rw [hempty, Finset.coe_empty, convexHull_empty] at hp
    exact absurd hp (Set.notMem_empty p)
  · let i0 : Fin n := ⟨0, hn⟩
    let δ : ℝ := univ.sup' ⟨i0, mem_univ i0⟩ (fun i => ‖x i - y i‖)
    have hδ_le : ∀ i, ‖x i - y i‖ ≤ δ := fun i => Finset.le_sup' (fun j => ‖x j - y j‖) (mem_univ i)
    have hδ_lt : δ < c / 2 := (Finset.sup'_lt_iff ⟨i0, mem_univ i0⟩).mpr fun j _ => hclose j
    let r : ℝ := c - 2 * δ
    have hr : 0 < r := by dsimp [r]; linarith
    refine ⟨R₁, hR₁, t, R₂, hR₂, ?_⟩
    dsimp only
    rintro z₀ ⟨p, hp, rfl⟩
    rw [mem_interior]
    refine ⟨Metric.ball (t + proj_xy (R₁.toEuclideanLin p)) r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let Kx : Set ℝ² := (fun q => proj_xy (R₂.toEuclideanLin q)) ''
      convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³)
    change z ∈ Kx
    by_contra hz_not
    have hcomp_x : IsCompact (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³)) :=
      (univ.image x).finite_toSet.isCompact_convexHull ℝ
    have hf₂ : Continuous (fun q => proj_xy (R₂.toEuclideanLin q)) :=
      proj_xy_continuous.comp (LinearMap.continuous_of_finiteDimensional _)
    have hclosed_Kx : IsClosed Kx := (hcomp_x.image hf₂).isClosed
    have hconv_Kx : Convex ℝ Kx :=
      (convex_convexHull ℝ _).linear_image
        ((LinearMap.mk ⟨proj_xy, proj_xy_add⟩ proj_xy_smul).comp R₂.toEuclideanLin)
    obtain ⟨f, α, hα, hf_gt⟩ :=
      geometric_hahn_banach_point_closed hconv_Kx hclosed_Kx hz_not
    let e0 : ℝ² := !₂[1, 0]
    let e1 : ℝ² := !₂[0, 1]
    let g : ℝ² := !₂[-f e0, -f e1]
    have hf_eq : ∀ v : ℝ², -f v = ⟪g, v⟫ := by
      intro v
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      simp only [g, e0, e1, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    have hx_ne : Kx.Nonempty :=
      ⟨proj_xy (R₂.toEuclideanLin p), p, hp, rfl⟩
    have hg0 : g ≠ 0 := by
      intro hg
      obtain ⟨v₀, hv₀⟩ := hx_ne
      have h1 := hα.trans (hf_gt v₀ hv₀)
      have h2 : -f v₀ < -f z := neg_lt_neg h1
      rw [hf_eq, hf_eq, hg, inner_zero_left, inner_zero_left] at h2
      exact lt_irrefl 0 h2
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let u : ℝ² := (1 / ‖g‖) • g
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hgn.le), one_div, inv_mul_cancel₀ hgn.ne']
    have hu_sq : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hu_sep : ∀ v ∈ Kx, ⟪u, v⟫ < ⟪u, z⟫ := by
      intro v hv
      have h1 : f z < f v := hα.trans (hf_gt v hv)
      have h2 : -f v < -f z := neg_lt_neg h1
      rw [hf_eq, hf_eq] at h2
      have hinv : 0 < 1 / ‖g‖ := div_pos one_pos hgn
      dsimp [u]
      rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_lt_mul_of_pos_left h2 hinv
    obtain ⟨wp, hwp0, hwp1, hwp_eq⟩ := mem_convexHull_fin_image hp
    let p' : ℝ³ := ∑ i, wp i • y i
    have hp' : p' ∈ convexHull ℝ ((univ.image y : Finset ℝ³) : Set ℝ³) :=
      sum_smul_mem_convexHull y hwp0 hwp1
    have hpp' : ‖p - p'‖ ≤ δ := by
      rw [← hwp_eq]
      exact norm_sum_sub_le x y wp hwp0 hwp1 δ hδ_le
    have hproj_p : ‖(t + proj_xy (R₁.toEuclideanLin p)) - (t + proj_xy (R₁.toEuclideanLin p'))‖ ≤ δ := by
      rw [add_sub_add_left_eq_sub, ← proj_xy_sub, ← map_sub]
      exact (norm_viewPt_le hR₁ (p - p')).trans hpp'
    let zy : ℝ² := z + δ • u
    have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans (hδ_le i0)
    have hzy_ball : ‖zy - (t + proj_xy (R₁.toEuclideanLin p'))‖ ≤ c := by
      have htri1 : ‖zy - z‖ ≤ δ := by
        simp only [zy, add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hδ_nn]
        exact le_rfl
      have htri2 := norm_add_le (zy - z) (z - (t + proj_xy (R₁.toEuclideanLin p)))
      have htri3 := norm_add_le ((zy - z) + (z - (t + proj_xy (R₁.toEuclideanLin p))))
        ((t + proj_xy (R₁.toEuclideanLin p)) - (t + proj_xy (R₁.toEuclideanLin p')))
      have heq : zy - (t + proj_xy (R₁.toEuclideanLin p')) =
          (zy - z + (z - (t + proj_xy (R₁.toEuclideanLin p)))) +
            ((t + proj_xy (R₁.toEuclideanLin p)) - (t + proj_xy (R₁.toEuclideanLin p'))) := by
        abel
      rw [heq]
      linarith
    obtain ⟨q', hq', hzy_eq⟩ := hcov p' hp' zy hzy_ball
    obtain ⟨wq, hwq0, hwq1, hwq_eq⟩ := mem_convexHull_fin_image hq'
    let q : ℝ³ := ∑ i, wq i • x i
    have hq : q ∈ convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) :=
      sum_smul_mem_convexHull x hwq0 hwq1
    let zx : ℝ² := proj_xy (R₂.toEuclideanLin q)
    have hzx_mem : zx ∈ Kx := ⟨q, hq, rfl⟩
    have hqq' : ‖q' - q‖ ≤ δ := by
      rw [← hwq_eq]
      rw [norm_sub_rev]
      exact norm_sum_sub_le x y wq hwq0 hwq1 δ hδ_le
    have hzy_zx : ‖zy - zx‖ ≤ δ := by
      rw [← hzy_eq]
      dsimp [zx]
      rw [← proj_xy_sub, ← map_sub]
      exact (norm_viewPt_le hR₂ (q' - q)).trans hqq'
    have hcs : ⟪u, zy - zx⟫ ≤ δ := by
      calc ⟪u, zy - zx⟫ ≤ ‖u‖ * ‖zy - zx‖ := real_inner_le_norm u (zy - zx)
        _ = ‖zy - zx‖ := by rw [hu_norm, one_mul]
        _ ≤ δ := hzy_zx
    have hu_zy : ⟪u, zy⟫ = ⟪u, z⟫ + δ := by
      dsimp [zy]
      rw [inner_add_right, inner_smul_right, hu_sq, mul_one]
    have hle : ⟪u, z⟫ ≤ ⟪u, zx⟫ := by
      rw [inner_sub_right, hu_zy] at hcs
      linarith
    exact absurd (hu_sep zx hzx_mem) (not_lt.mpr hle)

/-- **(S3) `RupertOpen`:** `IsRupert` is open on indexed finite configurations. -/
theorem rupertOpen {n : ℕ} (y : Fin n → ℝ³) (hy : IsRupert (univ.image y)) :
    ∃ ρ > 0, ∀ x : Fin n → ℝ³, (∀ i, ‖x i - y i‖ < ρ) → IsRupert (univ.image x) := by
  obtain ⟨R₁, R₂, t, c, hc, hclear⟩ := clearOfRupert (univ.image y) hy
  exact ⟨c / 2, half_pos hc, fun x hx => rupertNear y x R₁ R₂ t c hclear hx⟩

/-! ### Translation and positive scaling invariance of `IsRupert` -/

lemma isRupert_translate_aux (V : Finset ℝ³) (a : ℝ³) (h : IsRupert V) :
    IsRupert (V.image (· + a)) := by
  obtain ⟨R₁, hR₁, t, R₂, hR₂, hsub⟩ := h
  let Δ := proj_xy (R₂.toEuclideanLin a) - proj_xy (R₁.toEuclideanLin a)
  refine ⟨R₁, hR₁, t + Δ, R₂, hR₂, ?_⟩
  let A : ℝ³ →ᵃ[ℝ] ℝ³ := ⟨(· + a), LinearMap.id, fun x v => by simp [vadd_eq_add]; abel⟩
  have hA : (V.image (· + a) : Set ℝ³) = A '' (V : Set ℝ³) := by
    ext v; simp [A]
  have hhull : convexHull ℝ ((V.image (· + a) : Finset ℝ³) : Set ℝ³) =
      A '' convexHull ℝ (V : Set ℝ³) := by
    rw [hA, AffineMap.image_convexHull]
  have houter : {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ ((V.image (· + a) : Finset ℝ³) : Set ℝ³)} =
      (· + proj_xy (R₂.toEuclideanLin a)) ''
        {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)} := by
    rw [hhull]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨proj_xy (R₂.toEuclideanLin q), ⟨q, hq, rfl⟩,
        by dsimp [A]; rw [map_add, proj_xy_add]⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q + a, ⟨q, hq, rfl⟩, by rw [map_add, proj_xy_add]⟩
  dsimp only
  rw [houter, hhull]
  rintro z ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hmem : t + proj_xy (R₁.toEuclideanLin p) ∈
      interior {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)} :=
    hsub ⟨p, hp, rfl⟩
  have heq : t + Δ + proj_xy (R₁.toEuclideanLin (A p)) =
      (t + proj_xy (R₁.toEuclideanLin p)) + proj_xy (R₂.toEuclideanLin a) := by
    change t + Δ + proj_xy (R₁.toEuclideanLin (p + a)) = _
    rw [map_add, proj_xy_add]
    dsimp [Δ]; abel
  rw [heq]
  have himg := (Homeomorph.addRight (proj_xy (R₂.toEuclideanLin a))).image_interior
    {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)}
  change (Homeomorph.addRight (proj_xy (R₂.toEuclideanLin a))) (t + proj_xy (R₁.toEuclideanLin p)) ∈
    interior ((Homeomorph.addRight (proj_xy (R₂.toEuclideanLin a))) ''
      {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)})
  rw [← himg]
  exact ⟨t + proj_xy (R₁.toEuclideanLin p), hmem, rfl⟩

/-- `IsRupert` is invariant under translation of all vertices. -/
theorem isRupert_translate (V : Finset ℝ³) (a : ℝ³) :
    IsRupert (V.image (· + a)) ↔ IsRupert V := by
  constructor
  · intro h
    have h' := isRupert_translate_aux (V.image (· + a)) (-a) h
    have himg : (V.image (· + a)).image (· + (-a)) = V := by
      ext v; simp
    rwa [himg] at h'
  · exact isRupert_translate_aux V a

lemma isRupert_smul_aux (V : Finset ℝ³) {s : ℝ} (hs : 0 < s) (h : IsRupert V) :
    IsRupert (V.image (s • ·)) := by
  obtain ⟨R₁, hR₁, t, R₂, hR₂, hsub⟩ := h
  refine ⟨R₁, hR₁, s • t, R₂, hR₂, ?_⟩
  let L : ℝ³ →ₗ[ℝ] ℝ³ := s • LinearMap.id
  have hL : (V.image (s • ·) : Set ℝ³) = L.toAffineMap '' (V : Set ℝ³) := by
    ext v; simp [L]
  have hhull : convexHull ℝ ((V.image (s • ·) : Finset ℝ³) : Set ℝ³) =
      L.toAffineMap '' convexHull ℝ (V : Set ℝ³) := by
    rw [hL, AffineMap.image_convexHull]
  have houter : {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ ((V.image (s • ·) : Finset ℝ³) : Set ℝ³)} =
      (s • ·) '' {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)} := by
    rw [hhull]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, L, LinearMap.coe_toAffineMap, LinearMap.smul_apply,
      LinearMap.id_apply]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨proj_xy (R₂.toEuclideanLin q), ⟨q, hq, rfl⟩, by rw [map_smul, proj_xy_smul]⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨s • q, ⟨q, hq, rfl⟩, by rw [map_smul, proj_xy_smul]⟩
  dsimp only
  rw [houter, hhull]
  rintro z ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hmem : t + proj_xy (R₁.toEuclideanLin p) ∈
      interior {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)} :=
    hsub ⟨p, hp, rfl⟩
  have heq : s • t + proj_xy (R₁.toEuclideanLin (L.toAffineMap p)) =
      s • (t + proj_xy (R₁.toEuclideanLin p)) := by
    simp only [L, LinearMap.coe_toAffineMap, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      proj_xy_smul, smul_add]
  rw [heq]
  have himg := (Homeomorph.smulOfNeZero s hs.ne' : ℝ² ≃ₜ ℝ²).image_interior
    {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)}
  change (Homeomorph.smulOfNeZero s hs.ne' : ℝ² ≃ₜ ℝ²) (t + proj_xy (R₁.toEuclideanLin p)) ∈
    interior ((Homeomorph.smulOfNeZero s hs.ne' : ℝ² ≃ₜ ℝ²) ''
      {proj_xy (R₂.toEuclideanLin q) | q ∈ convexHull ℝ (V : Set ℝ³)})
  rw [← himg]
  exact ⟨t + proj_xy (R₁.toEuclideanLin p), hmem, rfl⟩

/-- `IsRupert` is invariant under positive scaling of all vertices. -/
theorem isRupert_smul (V : Finset ℝ³) {s : ℝ} (hs : 0 < s) :
    IsRupert (V.image (s • ·)) ↔ IsRupert V := by
  constructor
  · intro h
    have h' := isRupert_smul_aux (V.image (s • ·)) (inv_pos.mpr hs) h
    have himg : (V.image (s • ·)).image (s⁻¹ • ·) = V := by
      ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [inv_smul_smul₀ hs.ne']
      · intro hv; exact ⟨s • v, ⟨v, hv, rfl⟩, inv_smul_smul₀ hs.ne' v⟩
    rwa [himg] at h'
  · exact isRupert_smul_aux V hs

/-! ### (c) Satisfiability for `(S2)` on the square `[-1, 1]² ⊂ ℝ³` -/

def sqVerts : Fin 4 → ℝ³ :=
  ![!₂[1, 1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0], !₂[1, -1, 0]]

noncomputable def sqR1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/5, 0, 4/5; 4/5, 0, -3/5; 0, 1, 0]

lemma sqR1_mem_SO3 : sqR1 ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqR1, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [sqR1]
    norm_num

lemma one_mem_SO3 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ SO3 :=
  Submonoid.one_mem _

/-- **(S2) Satisfiability:** The square `sqVerts` has an explicit clearance-`1/5` passage
`(sqR1, 1, 0)`, so any 4-point configuration within `< 1/10` of `sqVerts` is Rupert. -/
theorem sqVerts_rupertClear : RupertClear (univ.image sqVerts) sqR1 1 0 (1 / 5) := by
  refine ⟨sqR1_mem_SO3, one_mem_SO3, fun p hp z hz => ?_⟩
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_fin_image hp
  have hcoord : ∀ v : ℝ², |v 0| ≤ 1 → |v 1| ≤ 1 →
      v ∈ (fun q => proj_xy ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin q)) ''
        convexHull ℝ ((univ.image sqVerts : Finset ℝ³) : Set ℝ³) := by
    intro v hv0 hv1
    let a0 : ℝ := ((1 + v 0) / 2) * ((1 + v 1) / 2)
    let a1 : ℝ := ((1 - v 0) / 2) * ((1 + v 1) / 2)
    let a2 : ℝ := ((1 - v 0) / 2) * ((1 - v 1) / 2)
    let a3 : ℝ := ((1 + v 0) / 2) * ((1 - v 1) / 2)
    let aw : Fin 4 → ℝ := ![a0, a1, a2, a3]
    have h0 : 0 ≤ a0 := mul_nonneg (div_nonneg (by linarith [(abs_le.1 hv0).1]) (by norm_num))
      (div_nonneg (by linarith [(abs_le.1 hv1).1]) (by norm_num))
    have h1 : 0 ≤ a1 := mul_nonneg (div_nonneg (by linarith [(abs_le.1 hv0).2]) (by norm_num))
      (div_nonneg (by linarith [(abs_le.1 hv1).1]) (by norm_num))
    have h2 : 0 ≤ a2 := mul_nonneg (div_nonneg (by linarith [(abs_le.1 hv0).2]) (by norm_num))
      (div_nonneg (by linarith [(abs_le.1 hv1).2]) (by norm_num))
    have h3 : 0 ≤ a3 := mul_nonneg (div_nonneg (by linarith [(abs_le.1 hv0).1]) (by norm_num))
      (div_nonneg (by linarith [(abs_le.1 hv1).2]) (by norm_num))
    have haw0 : ∀ i, 0 ≤ aw i := fun i => by fin_cases i <;> assumption
    have haw1 : ∑ i, aw i = 1 := by
      simp only [Fin.sum_univ_four, aw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        a0, a1, a2, a3]
      ring
    refine ⟨∑ i, aw i • sqVerts i, sum_smul_mem_convexHull sqVerts haw0 haw1, ?_⟩
    ext k
    fin_cases k <;>
      simp [proj_xy, Matrix.toEuclideanLin, Fin.sum_univ_four, sqVerts, aw, a0, a1, a2, a3] <;>
      ring
  have hp0 : |p 0| ≤ 1 := by
    rw [← hwp]
    have heq : (∑ i, w i • sqVerts i) 0 = w 0 - w 1 - w 2 + w 3 := by
      simp [Fin.sum_univ_four, sqVerts]; ring
    rw [heq, abs_le]
    have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by simpa [Fin.sum_univ_four] using hw1
    constructor <;> linarith [hw0 0, hw0 1, hw0 2, hw0 3]
  have hproj1 : proj_xy (sqR1.toEuclideanLin p) = !₂[(3/5 : ℝ) * p 0, (4/5 : ℝ) * p 0] := by
    have hp2 : p 2 = 0 := by
      rw [← hwp]
      simp [Fin.sum_univ_four, sqVerts]
    ext k
    fin_cases k <;>
      simp [proj_xy, sqR1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_three, hp2]
  rw [zero_add, hproj1] at hz
  have hdz0 : |z 0 - (3/5 : ℝ) * p 0| ≤ 1 / 5 := by
    have h := (PiLp.norm_apply_le (z - !₂[(3/5 : ℝ) * p 0, (4/5 : ℝ) * p 0]) 0).trans hz
    simpa [Real.norm_eq_abs] using h
  have hdz1 : |z 1 - (4/5 : ℝ) * p 0| ≤ 1 / 5 := by
    have h := (PiLp.norm_apply_le (z - !₂[(3/5 : ℝ) * p 0, (4/5 : ℝ) * p 0]) 1).trans hz
    simpa [Real.norm_eq_abs] using h
  refine hcoord z ?_ ?_
  · rw [abs_le] at hp0 hdz0 ⊢
    constructor <;> linarith
  · rw [abs_le] at hp0 hdz1 ⊢
    constructor <;> linarith

example (x : Fin 4 → ℝ³) (hx : ∀ i, ‖x i - sqVerts i‖ < 1 / 10) :
    IsRupert (univ.image x) :=
  rupertNear sqVerts x sqR1 1 0 (1 / 5) sqVerts_rupertClear (fun i => by
    have h := hx i; norm_num at h ⊢; exact h)

end Minimality.RupertStable
