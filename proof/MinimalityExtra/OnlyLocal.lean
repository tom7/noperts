module

public import MinimalityExtra
public import MinimalityExtra.PassageSymmetry
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.TriangularShadow

/-!
# Solids with only local passages

Compactness: The poses in which a shadow of `v` fits into a closed shadow of `v` form a closed set, also
when `v` varies, and the offset of a fit is bounded. So the fits of families near `v` stay in any
open set that contains all fits of `v` (`Robust.eventually_fits_mem`).

Example: A solid with a third turn and mirrors, made of the points `k - A e_i`, `k + E + B e_i` and the apex
`k - a` (numbers stand for multiples of `(1, 1, 1)`). The edges from the apex to `k - A e_i` make acute angles if
`a (3 a - 2 A) > 0`, and in a suitable range the acute corner theorem applies
(`isLocallyRupert_threefold`). The Septopert and the SeptopertM18 have right angles there, `a = 0` and
`3 a = 2 A`, and both become acute when the apex is pulled out. This keeps the symmetries
(`mapsTo_of_pull`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {ι : Type*}

/-! ## Compactness -/

/-- In each screen direction the outer shadow reaches at least as far as each inner point. -/
def Fit (w : ι → ℝ³) (p : M₃ × ℝ² × M₃) : Prop :=
  ∀ m : ℝ², ∀ i, ∃ j, ⟪m, p.2.1 + sh p.1 (w i)⟫ ≤ ⟪m, sh p.2.2 (w j)⟫

theorem Fit.mem_convexHull [Finite ι] {w : ι → ℝ³} {p : M₃ × ℝ² × M₃} (h : Fit w p) (i : ι) :
    p.2.1 + sh p.1 (w i) ∈ convexHull ℝ (Set.range fun j => sh p.2.2 (w j)) := by
  by_contra hi
  obtain ⟨m, hm⟩ := exists_separating hi
  obtain ⟨j, hj⟩ := h m i
  exact (hm j).not_ge hj

theorem fit_of_mem_convexHull {w : ι → ℝ³} {p : M₃ × ℝ² × M₃}
    (h : ∀ i, p.2.1 + sh p.1 (w i) ∈ convexHull ℝ (Set.range fun j => sh p.2.2 (w j))) : Fit w p := by
  intro m i
  by_contra hcon
  push Not at hcon
  have hle : convexHull ℝ (Set.range fun j => sh p.2.2 (w j)) ⊆
      {y | ⟪m, y⟫ < ⟪m, p.2.1 + sh p.1 (w i)⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₗ ℝ² m).isLinear _)
    rintro _ ⟨j, rfl⟩
    exact hcon j
  have h1 : ⟪m, p.2.1 + sh p.1 (w i)⟫ < ⟪m, p.2.1 + sh p.1 (w i)⟫ := hle (h i)
  exact lt_irrefl _ h1

theorem Pass.fit {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) : Fit w (Ri, o, Ro) := by
  intro m i
  by_cases hm : m = 0
  · exact ⟨i, by simp [hm]⟩
  · obtain ⟨j, hj⟩ := h m hm i
    exact ⟨j, hj.le⟩

theorem Fit.norm_offset_le [Nonempty ι] {w : ι → ℝ³} {p : M₃ × ℝ² × M₃} (h : Fit w p)
    (hRi : p.1 ∈ SO3) (hRo : p.2.2 ∈ SO3) {C : ℝ} (hC : ∀ i, ‖w i‖ ≤ C) : ‖p.2.1‖ ≤ 2 * C := by
  obtain ⟨j, hj⟩ := h p.2.1 (Classical.arbitrary ι)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hj
  have h1 := (norm_sh_le hRi (w (Classical.arbitrary ι))).trans (hC _)
  have h2 := (norm_sh_le hRo (w j)).trans (hC _)
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm p.2.1 (sh p.1 (w (Classical.arbitrary ι))))
  have h4 := real_inner_le_norm p.2.1 (sh p.2.2 (w j))
  have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg p.2.1)
  have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg p.2.1)
  by_contra hcon
  push Not at hcon
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary ι))
  nlinarith [mul_lt_mul_of_pos_left hcon (show 0 < ‖p.2.1‖ by linarith)]

theorem isClosed_fit_aux (m : ℝ²) (i j : ι) : IsClosed {z : (ι → ℝ³) × (M₃ × ℝ² × M₃) |
    ⟪m, z.2.2.1 + sh z.2.1 (z.1 i)⟫ ≤ ⟪m, sh z.2.2.2 (z.1 j)⟫} := by
  have c1 : Continuous fun z : (ι → ℝ³) × (M₃ × ℝ² × M₃) => (z.2.1, z.1 i) := by fun_prop
  have c2 : Continuous fun z : (ι → ℝ³) × (M₃ × ℝ² × M₃) => (z.2.2.2, z.1 j) := by fun_prop
  have c3 : Continuous fun z : (ι → ℝ³) × (M₃ × ℝ² × M₃) => z.2.2.1 := by fun_prop
  have d1 := continuous_sh.comp c1
  have d2 := continuous_sh.comp c2
  exact isClosed_le (continuous_const.inner (c3.add d1)) (continuous_const.inner d2)

theorem isClosed_fit [Finite ι] : IsClosed {z : (ι → ℝ³) × (M₃ × ℝ² × M₃) | Fit z.1 z.2} := by
  have e : {z : (ι → ℝ³) × (M₃ × ℝ² × M₃) | Fit z.1 z.2} = ⋂ m : ℝ², ⋂ i, ⋃ j,
      {z | ⟪m, z.2.2.1 + sh z.2.1 (z.1 i)⟫ ≤ ⟪m, sh z.2.2.2 (z.1 j)⟫} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_iUnion]
    exact Iff.rfl
  rw [e]
  exact isClosed_iInter fun m => isClosed_iInter fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_fit_aux m i j

/-- **Compactness.** If an open set `U` of poses contains all fits of `v`, it contains all fits of all
families near `v`. -/
theorem eventually_fits_mem [Fintype ι] {v : ι → ℝ³} {U : Set (M₃ × ℝ² × M₃)} (hU : IsOpen U)
    (h : ∀ p : M₃ × ℝ² × M₃, p.1 ∈ SO3 → p.2.2 ∈ SO3 → Fit v p → p ∈ U) :
    ∀ᶠ w in 𝓝 v, ∀ p : M₃ × ℝ² × M₃, p.1 ∈ SO3 → p.2.2 ∈ SO3 → Fit w p → p ∈ U := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Eventually.of_forall fun w p h1 h2 _ => h p h1 h2 fun _ i => isEmptyElim i
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + ∑ j, ‖v j‖ := ⟨_, rfl⟩
  have hK : IsCompact ((SO3 : Set M₃) ×ˢ (Metric.closedBall (0 : ℝ²) (2 * C) ×ˢ (SO3 : Set M₃))) :=
    isCompact_SO3.prod ((isCompact_closedBall _ _).prod isCompact_SO3)
  have key : ∀ᶠ w in 𝓝 v, ∀ p ∈ (SO3 : Set M₃) ×ˢ (Metric.closedBall (0 : ℝ²) (2 * C) ×ˢ (SO3 : Set M₃)),
      Fit w p → p ∈ U := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    by_cases hpU : p ∈ U
    · filter_upwards [(hU.preimage continuous_snd).mem_nhds (x := (v, p)) hpU] with z hz _
      exact hz
    · have hn : ¬ Fit v p := fun hf => hpU (h p hp.1 hp.2.2 hf)
      filter_upwards [isClosed_fit.isOpen_compl.mem_nhds (x := (v, p)) hn] with z hz hf
      exact absurd hf hz
  have hb : ∀ᶠ w in 𝓝 v, ∀ i, ‖w i‖ ≤ C := by
    rw [eventually_all]
    intro i
    have h1 : ‖v i‖ < C := by
      have := Finset.single_le_sum (f := fun j => ‖v j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    exact (((continuous_apply i).norm.tendsto v).eventually (gt_mem_nhds h1)).mono fun _ h => h.le
  filter_upwards [key, hb] with w hw hwb p h1 h2 hf
  exact hw p ⟨h1, mem_closedBall_zero_iff.mpr (hf.norm_offset_le h1 h2 hwb), h2⟩ hf

end Robust

namespace MinimalityExtra

theorem fitsNearSymmetryBoundPassages : FitsNearSymmetryBoundPassages := by
  intro n v ε h Ri hRi o Ro hRo hsub
  exact h Ri hRi Ro hRo o (Robust.pass_of_subset hsub).fit.mem_convexHull

theorem fitsNearSymmetryIsStable : FitsNearSymmetryIsStable := by
  intro n v ε h
  let S : Set (Matrix (Fin 3) (Fin 3) ℝ) := {g | g ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)}
  let U : Set (Matrix (Fin 3) (Fin 3) ℝ × ℝ² × Matrix (Fin 3) (Fin 3) ℝ) :=
    ⋃ g ∈ S, ⋂ i, ⋂ j, {p | |(p.1 - Matrix.diagonal ![1, 1, g.det] * p.2.2 * g) i j| < ε}
  have hU : IsOpen U := by
    refine isOpen_biUnion fun g _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine isOpen_lt (continuous_abs.comp (Continuous.matrix_elem ?_ i j)) continuous_const
    exact continuous_fst.sub ((continuous_const.matrix_mul
      (continuous_snd.comp continuous_snd)).matrix_mul continuous_const)
  have hv := Robust.eventually_fits_mem hU (v := v) fun p h1 h2 hf => by
    obtain ⟨g, hg, hs, hd⟩ := h p.1 h1 p.2.2 h2 p.2.1 hf.mem_convexHull
    exact Set.mem_biUnion (show g ∈ S from ⟨hg, hs⟩) (Set.mem_iInter₂.mpr hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨δ, hδ, fun w hw hs Ri hRi Ro hRo o hf => ?_⟩
  have hd : dist w v < δ := (dist_pi_lt_iff hδ).mpr fun i => by rw [dist_eq_norm]; exact hw i
  obtain ⟨g, hg, hgd⟩ := Set.mem_iUnion₂.mp
    (hball hd (Ri, o, Ro) hRi hRo (Robust.fit_of_mem_convexHull hf))
  exact ⟨g, hg.1, hs g hg.1 hg.2, Set.mem_iInter₂.mp hgd⟩

/-! ## Pulling out the apex keeps the symmetries -/

theorem inner_map_of_orthogonal {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) (x y : ℝ³) :
    ⟪g.toEuclideanLin x, g.toEuclideanLin y⟫ = ⟪x, y⟫ := by
  rw [← Robust.inner_transpose, ← tel_mul, hg]; simp

theorem norm_map_of_orthogonal {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) (x : ℝ³) :
    ‖g.toEuclideanLin x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _ (g.toEuclideanLin x), inner_map_of_orthogonal hg,
    ← norm_eq_sqrt_real_inner]

/-- Let `s e` be the center of gravity of the points `v`, and let the apex `v 6 = a e` be the only
point at its distance from there. Then each symmetry of `v` fixes the apex and the direction `e`, so it is
also a symmetry after the apex is moved along `e`. -/
theorem mapsTo_of_pull {v w : Fin 7 → ℝ³} {e : ℝ³} {s a t : ℝ} (hinj : Function.Injective v)
    (hsum : ∑ j, v j = (7 * s) • e) (h6 : v 6 = a • e) (has : a ≠ s)
    (hne : ∀ i, i ≠ 6 → ‖v i - s • e‖ ≠ ‖v 6 - s • e‖)
    (hw : ∀ i, i ≠ 6 → w i = v i) (hw6 : w 6 = v 6 + t • e)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) {b : ℝ³}
    (hb : Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) :
    Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w) := by
  have hx : ∀ i, ∃ j, v j = g.toEuclideanLin (v i) + b := fun i => hb ⟨i, rfl⟩
  choose σ hσ using hx
  have hσi : Function.Injective σ := by
    intro i j hij
    have h1 : g.toEuclideanLin (v i) = g.toEuclideanLin (v j) := by
      have := hσ i
      rw [hij, hσ j] at this
      exact (add_right_cancel this).symm
    have h2 := congrArg gᵀ.toEuclideanLin h1
    rw [← tel_mul, ← tel_mul, hg] at h2
    exact hinj (by simpa using h2)
  have hG : g.toEuclideanLin (s • e) + b = s • e := by
    have h1 : ∑ j, v (σ j) = ∑ j, v j :=
      (Finite.injective_iff_bijective.mp hσi).sum_comp v
    simp only [hσ, Finset.sum_add_distrib, ← map_sum, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at h1
    rw [mul_smul, map_smul] at h1
    have h2 : (7 : ℝ) • (g.toEuclideanLin (s • e) + b) = (7 : ℝ) • (s • e) := by
      rw [← h1]; module
    exact smul_right_injective _ (by norm_num : (7 : ℝ) ≠ 0) h2
  have hdiff : ∀ i, v (σ i) - s • e = g.toEuclideanLin (v i - s • e) := by
    intro i
    rw [map_sub, hσ i]
    linear_combination (norm := module) hG
  have hσ6 : σ 6 = 6 := by
    by_contra hcon
    exact hne _ hcon (by rw [hdiff, norm_map_of_orthogonal hg])
  have he : g.toEuclideanLin e = e := by
    have h1 := hdiff 6
    rw [hσ6, h6, ← sub_smul, map_smul] at h1
    exact (smul_right_injective _ (sub_ne_zero.mpr has) h1).symm
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 6
  · refine ⟨6, ?_⟩
    have h1 := hσ 6
    rw [hσ6] at h1
    simp only
    rw [hi, hw6, map_add, map_smul, he]
    nth_rewrite 1 [h1]
    abel
  · have hne' : σ i ≠ 6 := fun h => hi (hσi (h.trans hσ6.symm))
    exact ⟨σ i, by simp only [hw _ hne', hw _ hi, hσ]⟩

/-! ## The acute corner in the threefold family -/

/-- A combination of four points with positive weights is in the relative interior of their hull. The points
need not be different. -/
theorem mem_intrinsicInterior_four {c p q r : ℝ³} {l₀ l₁ l₂ l₃ : ℝ} (h₀ : 0 < l₀) (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) (h₃ : 0 < l₃) (h : l₀ + l₁ + l₂ + l₃ = 1) :
    l₀ • c + l₁ • p + l₂ • q + l₃ • r ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
  classical
  let f : Fin 4 → ℝ³ := ![c, p, q, r]
  let l : Fin 4 → ℝ := ![l₀, l₁, l₂, l₃]
  have hl : ∀ i, 0 < l i := by intro i; fin_cases i <;> simpa [l]
  have hW : ((Finset.univ.image f : Finset ℝ³) : Set ℝ³) = {c, p, q, r} := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, f, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  have hm : ∀ i ∈ Finset.univ, f i ∈ Finset.univ.image f := fun i _ =>
    Finset.mem_image_of_mem f (Finset.mem_univ i)
  have key := Minimality.TriangularShadow.mem_intrinsicInterior_of_pos_weights (Finset.univ.image f)
    (fun w => ∑ i ∈ Finset.univ.filter (fun i => f i = w), l i) (fun w hw => ?_) ?_
  · rw [hW] at key
    convert key using 1
    have : ∀ w ∈ Finset.univ.image f, (∑ i ∈ Finset.univ.filter (fun i => f i = w), l i) • w =
        ∑ i ∈ Finset.univ.filter (fun i => f i = w), l i • f i := by
      intro w _
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_fiberwise_of_maps_to hm]
    simp [Fin.sum_univ_four, f, l]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.sum_pos (fun i _ => hl i) ⟨i, by simp⟩
  · rw [Finset.sum_fiberwise_of_maps_to hm]
    simp [Fin.sum_univ_four, l, h]

/-- The solid with the points `k - A e_i`, `k + E + B e_i` and the apex `k - a`. -/
noncomputable def threefold (k A B E a : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[k - A, k, k], !₂[k, k - A, k], !₂[k, k, k - A], !₂[k + E + B, k + E, k + E],
    !₂[k + E, k + E + B, k + E], !₂[k + E, k + E, k + E + B], !₂[k - a, k - a, k - a]]

/-- The acute corner theorem at the apex `c = k - a`, seen along the edge to `k - A e_3`. In the frame of the
three edges at the apex, `k + E + B e_3` has the coordinates `x, x, x - B / A`. -/
theorem isLocallyRupert_threefold {k A B E a x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a * (3 * a - 2 * A)) (hx : (A * x + E) * (3 * a - A) = a * (3 * E + B + A))
    (h1 : 1 < 2 * x) (h2 : x < 1) (h3 : B < A * x) :
    IsLocallyRupert (Finset.univ.image (threefold k A B E a)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = x - B / A := ⟨_, rfl⟩
  have hAz : A * z = A * x - B := by rw [hz]; field_simp
  have hz0 : 0 < z := by
    by_contra hcon
    nlinarith
  have hzx : z < x := by
    have := div_pos hB hA
    linarith
  have hx0 : 0 < x := by linarith
  have hσ : a * (2 * x + z) = A * x + E + a := by
    refine mul_left_cancel₀ hA.ne' ?_
    linear_combination hx + a * hAz
  have hD : 3 * a - A ≠ 0 := by
    intro h0
    have : a = A / 3 := by linarith
    rw [this] at ha
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ³, c = !₂[k - a, k - a, k - a] := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ³, p = !₂[k - A, k, k] := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ³, r = !₂[k, k - A, k] := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ³, d = !₂[k, k, k - A] := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ³, q = !₂[k + E, k + E, k + E + B] := ⟨_, rfl⟩
  have eq : q = c + x • (p - c) + x • (r - c) + z • (d - c) := by
    rw [hc, hp, hr, hd, hq]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ
    · linear_combination -hσ
    · linear_combination -hσ + hAz
  have e3 : !₂[k + E + B, k + E, k + E] = c + z • (p - c) + x • (r - c) + x • (d - c) := by
    rw [hc, hp, hr, hd]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ + hAz
    · linear_combination -hσ
    · linear_combination -hσ
  have e4 : !₂[k + E, k + E + B, k + E] = c + x • (p - c) + z • (r - c) + x • (d - c) := by
    rw [hc, hp, hr, hd]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ
    · linear_combination -hσ + hAz
    · linear_combination -hσ
  -- a weight for `q`
  obtain ⟨l, hl0, hlz⟩ : ∃ l, max 0 ((x + z - 1) / (2 * x - 1)) < l ∧ l < z / x := by
    refine exists_between (max_lt (div_pos hz0 hx0) ?_)
    rw [div_lt_div_iff₀ (by linarith) hx0]
    nlinarith [mul_pos (sub_pos.mpr hzx) (sub_pos.mpr h2)]
  have hl1 : 0 < l := (le_max_left _ _).trans_lt hl0
  have hl2 : x + z - 1 < l * (2 * x - 1) :=
    (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hl0)
  have hl3 : l * x < z := (lt_div_iff₀ hx0).mp hlz
  have hin : ∀ y₁ y₂ : ℝ, l * x < y₁ → l * x < y₂ → y₁ + y₂ - 1 < l * (2 * x - 1) →
      ∃ t : ℝ, c + y₁ • (p - c) + y₂ • (r - c) + x • (d - c) + t • (d - c) ∈
        intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
    intro y₁ y₂ g1 g2 g3
    refine ⟨l * z - x, ?_⟩
    convert mem_intrinsicInterior_four (c := c) (p := p) (q := q) (r := r)
      (l₀ := 1 - (y₁ - l * x) - l - (y₂ - l * x)) (l₁ := y₁ - l * x) (l₂ := l) (l₃ := y₂ - l * x)
      (by linarith) (by linarith) hl1 (by linarith) (by ring) using 1
    rw [eq]; module
  have hmem : ∀ i, threefold k A B E a i ∈ Finset.univ.image (threefold k A B E a) := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine acuteCornerIsLocallyRupert _ c d p q r (hc ▸ hmem 6) (hp ▸ hmem 0) (hq ▸ hmem 5) (hr ▸ hmem 1)
    ?_ ?_ ?_ (Or.inl ?_)
  · refine Minimality.affineIndependent_of_det3 ?_
    have : Minimality.det3 (p - c) (r - c) (d - c) = A ^ 2 * (3 * a - A) := by
      rw [hc, hp, hr, hd]
      simp [Minimality.det3_expand]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hA.ne') hD
  · refine ⟨c + (1 / (2 * x)) • (q - c), ⟨1 - 1 / (2 * x), 1 / (2 * x), ?_, by positivity, by ring,
      by module⟩, z / (2 * x), by positivity, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    · rw [sub_pos, div_lt_one (by linarith)]; exact h1
    · have hxx : 1 / (2 * x) * x = 1 / 2 := by field_simp
      have hzz : z / (2 * x) = 1 / (2 * x) * z := by ring
      rw [eq, hzz]
      linear_combination (norm := module) (-hxx) • (p - c) + (-hxx) • (r - c)
  · intro v hv n1 n2 n3 n4
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    fin_cases i
    · exact absurd hp.symm n2
    · exact absurd hr.symm n4
    · refine Or.inr (Or.inl ⟨1, one_pos, Or.inl (Or.inl ?_)⟩)
      change !₂[k, k, k - A] - (1 : ℝ) • (d - c) = c
      rw [← hd]; module
    · left
      change ∃ t : ℝ, !₂[k + E + B, k + E, k + E] + t • (d - c) ∈ _
      rw [e3]
      exact hin z x hl3 (hl3.trans hzx) (by linarith)
    · left
      change ∃ t : ℝ, !₂[k + E, k + E + B, k + E] + t • (d - c) ∈ _
      rw [e4]
      exact hin x z (hl3.trans hzx) hl3 (by linarith)
    · exact absurd hq.symm n3
    · exact absurd hc.symm n1
  · rw [hc, hp, hd, Robust.inner3]
    simp
    linarith

/-! ## The Septopert and the SeptopertM18 -/

theorem pulledSeptopertIsLocallyRupert : PulledSeptopertIsLocallyRupert := by
  intro h hh
  have e : septopertPulled h = threefold 7 14 7 (-11) (-h) := by
    funext i; ext j; fin_cases i <;> fin_cases j <;> norm_num [septopertPulled, threefold]
  have hpos : 0 < 14 + 3 * h := by linarith
  have hk : 12 * h / (14 + 3 * h) < 4 := by rw [div_lt_iff₀ hpos]; linarith
  have hk0 : 0 < 12 * h / (14 + 3 * h) := by positivity
  rw [e]
  refine isLocallyRupert_threefold (x := (11 - 12 * h / (14 + 3 * h)) / 14) (by norm_num) (by norm_num)
    (by nlinarith) ?_ (by linarith) (by linarith) (by linarith)
  field_simp
  ring

theorem pulledSeptopertM18IsLocallyRupert : PulledSeptopertM18IsLocallyRupert := by
  intro h hh hh6
  have e : septopertM18Pulled h = threefold (9/32) (27/32) (14/32) (-6/32) (18/32 + h) := by
    funext i; ext j; fin_cases i <;> fin_cases j <;> norm_num [septopertM18Pulled, threefold] <;> ring
  have hpos : 0 < 27 + 96 * h := by linarith
  have hk : 23 * (18 + 32 * h) / (27 + 96 * h) < 21 := by rw [div_lt_iff₀ hpos]; linarith
  have hk0 : 8 < 23 * (18 + 32 * h) / (27 + 96 * h) := by rw [lt_div_iff₀ hpos]; linarith
  rw [e]
  refine isLocallyRupert_threefold (x := (23 * (18 + 32 * h) / (27 + 96 * h) + 6) / 27) (by norm_num)
    (by norm_num) (by nlinarith) ?_ (by linarith) (by linarith) (by linarith)
  field_simp
  ring

theorem norm_smul_ones_le (t : ℝ) : ‖t • (!₂[1, 1, 1] : ℝ³)‖ ≤ 2 * |t| := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  norm_num [Fin.sum_univ_three]

/-- The common part of the two theorems: a family `w h` in which the apex moves along the axis. -/
theorem exists_pull_radius {v : Fin 7 → ℝ³} {w : ℝ → Fin 7 → ℝ³} {s a c : ℝ} (hc : |c| ≤ 1)
    (hinj : Function.Injective v) (hsum : ∑ j, v j = (7 * s) • !₂[1, 1, 1])
    (h6 : v 6 = a • !₂[1, 1, 1]) (has : a ≠ s)
    (hne : ∀ i, i ≠ 6 → ‖v i - s • !₂[1, 1, 1]‖ ≠ ‖v 6 - s • !₂[1, 1, 1]‖)
    (hw : ∀ h i, i ≠ 6 → w h i = v i) (hw6 : ∀ h, w h 6 = v 6 + (c * h) • !₂[1, 1, 1])
    {ε : ℝ} (hfit : ShadowFitsOnlyNearSymmetry v ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → HasOnlyPassagesNearSymmetry (w h) ε := by
  obtain ⟨δ, hδ, H⟩ := fitsNearSymmetryIsStable 7 v ε hfit
  refine ⟨δ / 2, by positivity, fun h hh hhδ => fitsNearSymmetryBoundPassages 7 _ ε (H _ ?_ ?_)⟩
  · intro i
    by_cases hi : i = 6
    · rw [hi, hw6, add_sub_cancel_left]
      refine (norm_smul_ones_le _).trans_lt ?_
      rw [abs_mul, abs_of_pos hh]
      nlinarith
    · rw [hw h i hi, sub_self, norm_zero]; exact hδ
  · rintro g hg ⟨b, hb⟩
    exact ⟨b, mapsTo_of_pull hinj hsum h6 has hne (hw h) (hw6 h) (orth_iff' hg) hb⟩

theorem norm_ne_of_inner_ne {x y : ℝ³} (h : ⟪x, x⟫ ≠ ⟪y, y⟫) : ‖x‖ ≠ ‖y‖ := by
  intro h0
  exact h (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0])

theorem pulledSeptopertHasOnlyLocalPassages : PulledSeptopertHasOnlyLocalPassages := by
  intro ε hfit
  have key : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      HasOnlyPassagesNearSymmetry (septopertPulled h) ε := by
    refine exists_pull_radius (v := septopertPulled 0) (s := 9 / 7) (a := 7) (c := 1)
      (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ hfit
    · intro i j hij
      have e0 := congrArg (fun x : ℝ³ => x 0) hij
      have e1 := congrArg (fun x : ℝ³ => x 1) hij
      have e2 := congrArg (fun x : ℝ³ => x 2) hij
      revert e0 e1 e2
      fin_cases i <;> fin_cases j <;> norm_num [septopertPulled]
    · ext j; fin_cases j <;> norm_num [septopertPulled, Fin.sum_univ_seven]
    · ext j; fin_cases j <;> norm_num [septopertPulled]
    · intro i hi
      refine norm_ne_of_inner_ne ?_
      rw [Robust.inner3, Robust.inner3]
      revert hi
      fin_cases i <;> norm_num [septopertPulled]
    · intro h i hi
      revert hi
      fin_cases i <;> simp [septopertPulled]
    · intro h
      ext j; fin_cases j <;> simp [septopertPulled]
  obtain ⟨h₀, hh₀, H⟩ := key
  exact ⟨h₀, hh₀, fun h h1 h2 => ⟨pulledSeptopertIsLocallyRupert h h1, H h h1 h2⟩⟩

theorem pulledSeptopertM18HasOnlyLocalPassages : PulledSeptopertM18HasOnlyLocalPassages := by
  intro ε hfit
  have key : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      HasOnlyPassagesNearSymmetry (septopertM18Pulled h) ε := by
    refine exists_pull_radius (v := septopertM18Pulled 0) (s := 1 / 16) (a := -9 / 32) (c := -1)
      (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ hfit
    · intro i j hij
      have e0 := congrArg (fun x : ℝ³ => x 0) hij
      have e1 := congrArg (fun x : ℝ³ => x 1) hij
      revert e0 e1
      fin_cases i <;> fin_cases j <;> norm_num [septopertM18Pulled]
    · ext j; fin_cases j <;> norm_num [septopertM18Pulled, Fin.sum_univ_seven]
    · ext j; fin_cases j <;> norm_num [septopertM18Pulled]
    · intro i hi
      refine norm_ne_of_inner_ne ?_
      rw [Robust.inner3, Robust.inner3]
      revert hi
      fin_cases i <;> norm_num [septopertM18Pulled]
    · intro h i hi
      revert hi
      fin_cases i <;> simp [septopertM18Pulled]
    · intro h
      ext j; fin_cases j <;> simp [septopertM18Pulled] <;> ring
  obtain ⟨h₀, hh₀, H⟩ := key
  exact ⟨min h₀ 6, lt_min hh₀ (by norm_num), fun h h1 h2 =>
    ⟨pulledSeptopertM18IsLocallyRupert h h1 (h2.trans_le (min_le_right _ _)).le,
      H h h1 (h2.trans_le (min_le_left _ _))⟩⟩

end MinimalityExtra
