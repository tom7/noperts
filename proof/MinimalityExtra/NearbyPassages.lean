module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import Mathlib.Analysis.Matrix.Normed

/-!
# Passages of all solids near a given solid

Compactness: Let `K` be a compact set. If `L` is close to `K`, then every way to fit a shadow of `L` into a shadow of `L` is close to
a way to fit a shadow of `K` into a shadow of `K`, where contact is allowed (`fitsOfNearbySolids`). Nothing else is assumed about `L`: it can have any
number of vertices, and need not be a polytope.

So if `K` fits into its own shadows only in the trivial ways, then all passages of all solids near `K` are close to the symmetries of
`K` (`passagesNearSymmetries`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace MinimalityExtra

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## Statements -/

/-- The sets `K` and `L` are closer than `δ`: Each point of one of them has a point of the other one at a distance less than `δ`. -/
def AreWithin (δ : ℝ) (K L : Set ℝ³) : Prop :=
  (∀ x ∈ K, ∃ y ∈ L, dist x y < δ) ∧ ∀ y ∈ L, ∃ x ∈ K, dist x y < δ

/-- The shadow of `K` in the orientation `Ri`, shifted by `o`, lies in the shadow of `K` in the orientation `Ro`. The two shadows may touch, so
this is weaker than the condition for a passage. -/
def FitsItself (K : Set ℝ³) (Ri : M₃) (o : ℝ²) (Ro : M₃) : Prop :=
  { o + proj_xy (Ri.toEuclideanLin p) | p ∈ K } ⊆ { proj_xy (Ro.toEuclideanLin p) | p ∈ K }

/-- **Nearby solids have nearby fits.** Let `K` be compact. For every `ε > 0` there is a `δ > 0` such that for all sets `L` closer to `K` than
`δ`, each pose in which `L` fits into its own shadow is within `ε` of a pose in which `K` fits into its own shadow, with contact allowed.
In particular this holds for all passages of `L`. -/
def FitsOfNearbySolids : Prop :=
  ∀ K : Set ℝ³, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ K L →
    ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², FitsItself L Ri o Ro →
      ∃ Ri' ∈ SO3, ∃ Ro' ∈ SO3, ∃ o' : ℝ², FitsItself K Ri' o' Ro' ∧
        (∀ i j, |(Ri - Ri') i j| < ε) ∧ (∀ i j, |(Ro - Ro') i j| < ε) ∧ dist o o' < ε

/-- **All passages near a solid are near its symmetries.** Let `K` be compact, and suppose that `K` fits into its own shadows, even with
contact, only in the trivial ways: The inner copy is the outer one after a symmetry `g` of `K`, up to a shift. (If `g` is a reflection,
it is followed by the reflection `diag(1, 1, -1)` in the screen, which does not change the shadow.) Then for every `ε > 0` there is a `δ > 0` such that all
fits of all sets `L` closer to `K` than `δ`, and so all passages of `L`, are within `ε` of the trivial poses of `K`. The set `L` need
not have the symmetries of `K`. -/
def PassagesNearSymmetries : Prop :=
  ∀ K : Set ℝ³, IsCompact K →
    (∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², FitsItself K Ri o Ro →
      ∃ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ, (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) K K) ∧
        Ri = Matrix.diagonal ![1, 1, g.det] * Ro * g) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ K L →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², FitsItself L Ri o Ro →
        ∃ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ, (∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) K K) ∧
          ∀ i j, |(Ri - Matrix.diagonal ![1, 1, g.det] * Ro * g) i j| < ε

/-- The same for the hull of finitely many points `v`, with one `ε`: If the fits of `v` are within `ε` of the trivial poses, then so are
the fits of all sets close to the hull. -/
def FitsNearSymmetryBoundNearbySolids : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ³) (ε : ℝ), ShadowFitsOnlyNearSymmetry v ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ (convexHull ℝ (Set.range v)) L →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², FitsItself L Ri o Ro → IsNearSymmetryPose v ε Ri Ro

/-! ## Compactness -/

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

open Robust (sh)

theorem fitsItself_iff {K : Set ℝ³} {Ri Ro : M₃} {o : ℝ²} :
    FitsItself K Ri o Ro ↔ ∀ x ∈ K, ∃ y ∈ K, sh Ro y = o + sh Ri x :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- If `L` fits into its shadow, then `K` does so up to an error `2 δ`. -/
theorem FitsItself.approx {K L : Set ℝ³} {δ : ℝ} (hKL : AreWithin δ K L) {Ri Ro : M₃} {o : ℝ²} (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3)
    (h : FitsItself L Ri o Ro) : ∀ x ∈ K, ∃ y ∈ K, ‖o + sh Ri x - sh Ro y‖ ≤ 2 * δ := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hKL.1 x hx
  obtain ⟨b, hb, hab⟩ := fitsItself_iff.1 h a ha
  obtain ⟨y, hy, hyb⟩ := hKL.2 b hb
  refine ⟨y, hy, ?_⟩
  have e : o + sh Ri x - sh Ro y = sh Ri (x - a) - sh Ro (y - b) := by
    rw [Robust.sh_sub_right, Robust.sh_sub_right, hab]; abel
  rw [e]
  rw [dist_eq_norm] at hxa hyb
  linarith [norm_sub_le (sh Ri (x - a)) (sh Ro (y - b)), Robust.norm_sh_le hRi (x - a), Robust.norm_sh_le hRo (y - b)]

/-- Near a pose that is not a fit there are no approximate fits. -/
theorem eventually_not_approx {K : Set ℝ³} (hK : IsCompact K) {p : M₃ × ℝ² × M₃} (h : ¬ FitsItself K p.1 p.2.1 p.2.2) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), p), ¬ ∀ x ∈ K, ∃ y ∈ K, ‖z.2.2.1 + sh z.2.1 x - sh z.2.2.2 y‖ ≤ 2 * z.1 := by
  rw [fitsItself_iff] at h
  push Not at h
  obtain ⟨x, hx, hxy⟩ := h
  have key : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ∀ y ∈ K, 2 * z.1 < ‖z.2.2.1 + sh z.2.1 x - sh z.2.2.2 y‖ := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have c1 : Continuous fun q : (ℝ × (M₃ × ℝ² × M₃)) × ℝ³ => (q.1.2.1, x) := by fun_prop
    have c2 : Continuous fun q : (ℝ × (M₃ × ℝ² × M₃)) × ℝ³ => (q.1.2.2.2, q.2) := by fun_prop
    have c3 : Continuous fun q : (ℝ × (M₃ × ℝ² × M₃)) × ℝ³ => q.1.2.2.1 := by fun_prop
    have c4 : Continuous fun q : (ℝ × (M₃ × ℝ² × M₃)) × ℝ³ => 2 * q.1.1 := by fun_prop
    have c5 := ((c3.add (Robust.continuous_sh.comp c1)).sub (Robust.continuous_sh.comp c2)).norm
    refine c4.continuousAt.eventually_lt c5.continuousAt ?_
    simp only [mul_zero]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hxy y hy).symm)
  filter_upwards [key] with z hz hcon
  obtain ⟨y, hy, hle⟩ := hcon x hx
  exact (hz y hy).not_ge hle

/-- **Compactness.** If an open set `U` of poses contains all fits of `K`, it contains all fits of all sets close to `K`. -/
theorem exists_radius_fits_mem {K : Set ℝ³} (hK : IsCompact K) {U : Set (M₃ × ℝ² × M₃)} (hU : IsOpen U)
    (h : ∀ p : M₃ × ℝ² × M₃, p.1 ∈ SO3 → p.2.2 ∈ SO3 → FitsItself K p.1 p.2.1 p.2.2 → p ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ K L →
      ∀ p : M₃ × ℝ² × M₃, p.1 ∈ SO3 → p.2.2 ∈ SO3 → FitsItself L p.1 p.2.1 p.2.2 → p ∈ U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun L _ p h1 h2 _ => h p h1 h2 (by rintro _ ⟨x, hx, -⟩; exact hx.elim)⟩
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have key : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ (SO3 : Set M₃) ×ˢ (Metric.closedBall (0 : ℝ²) (2 * C + 2) ×ˢ (SO3 : Set M₃)),
      (∀ x ∈ K, ∃ y ∈ K, ‖p.2.1 + sh p.1 x - sh p.2.2 y‖ ≤ 2 * δ) → p ∈ U := by
    refine (Robust.isCompact_SO3.prod ((isCompact_closedBall _ _).prod
      Robust.isCompact_SO3)).eventually_forall_of_forall_eventually fun p hp => ?_
    by_cases hpU : p ∈ U
    · filter_upwards [(hU.preimage continuous_snd).mem_nhds (x := ((0 : ℝ), p)) hpU] with z hz _
      exact hz
    · filter_upwards [eventually_not_approx hK fun hf => hpU (h p hp.1 hp.2.2 hf)] with z hz hf
      exact absurd hf hz
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨min (r / 2) 1, by positivity, fun L hL p h1 h2 hf => ?_⟩
  have ha := hf.approx hL h1 h2
  refine H ?_ p ⟨h1, ?_, h2⟩ ha
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  · obtain ⟨y, hy, hle⟩ := ha x₀ hx₀
    have e : p.2.1 = (p.2.1 + sh p.1 x₀ - sh p.2.2 y) - sh p.1 x₀ + sh p.2.2 y := by abel
    rw [mem_closedBall_zero_iff, e]
    have h3 := (Robust.norm_sh_le h1 x₀).trans (hC _ hx₀)
    have h4 := (Robust.norm_sh_le h2 y).trans (hC _ hy)
    have h5 := norm_add_le ((p.2.1 + sh p.1 x₀ - sh p.2.2 y) - sh p.1 x₀) (sh p.2.2 y)
    have h6 := norm_sub_le (p.2.1 + sh p.1 x₀ - sh p.2.2 y) (sh p.1 x₀)
    linarith [min_le_right (r / 2) 1]

theorem fitsOfNearbySolids : FitsOfNearbySolids := by
  intro K hK ε hε
  let T : Set (M₃ × ℝ² × M₃) := {q | q.1 ∈ SO3 ∧ q.2.2 ∈ SO3 ∧ FitsItself K q.1 q.2.1 q.2.2}
  obtain ⟨δ, hδ, H⟩ := exists_radius_fits_mem hK (U := Metric.thickening ε T) Metric.isOpen_thickening
    fun p h1 h2 h3 => Metric.self_subset_thickening hε T ⟨h1, h2, h3⟩
  refine ⟨δ, hδ, fun L hL Ri hRi Ro hRo o hf => ?_⟩
  obtain ⟨⟨Ri', o', Ro'⟩, ⟨h1, h2, h3⟩, hd⟩ := Metric.mem_thickening_iff.1 (H L hL (Ri, o, Ro) hRi hRo hf)
  have h4 := max_lt_iff.1 hd
  have h5 := max_lt_iff.1 h4.2
  have entry : ∀ A B : M₃, dist A B < ε → ∀ i j, |(A - B) i j| < ε := fun A B h i j =>
    (Matrix.norm_apply_le_norm (A - B)).trans_lt (by rwa [dist_eq_norm] at h)
  exact ⟨Ri', h1, Ro', h2, o', h3, entry _ _ h4.1, entry _ _ h5.2, h5.1⟩

/-- The poses close to the poses with equal shadows given by a set `S` of matrices. -/
theorem isOpen_nearPoses (S : Set M₃) (ε : ℝ) :
    IsOpen {p : M₃ × ℝ² × M₃ | ∃ g ∈ S, ∀ i j, |(p.1 - Matrix.diagonal ![1, 1, g.det] * p.2.2 * g) i j| < ε} := by
  have e : {p : M₃ × ℝ² × M₃ | ∃ g ∈ S, ∀ i j, |(p.1 - Matrix.diagonal ![1, 1, g.det] * p.2.2 * g) i j| < ε} =
      ⋃ g ∈ S, ⋂ i, ⋂ j, {p | |(p.1 - Matrix.diagonal ![1, 1, g.det] * p.2.2 * g) i j| < ε} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
  rw [e]
  refine isOpen_biUnion fun g _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine isOpen_lt (continuous_abs.comp (Continuous.matrix_elem ?_ i j)) continuous_const
  exact continuous_fst.sub ((continuous_const.matrix_mul (continuous_snd.comp continuous_snd)).matrix_mul continuous_const)

theorem passagesNearSymmetries : PassagesNearSymmetries := by
  intro K hK h ε hε
  obtain ⟨δ, hδ, H⟩ := exists_radius_fits_mem hK (isOpen_nearPoses {g | g ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) K K} ε) fun p h1 h2 hf => by
      obtain ⟨g, hg, hb, e⟩ := h _ h1 _ h2 _ hf
      exact ⟨g, ⟨hg, hb⟩, fun i j => by rw [← e, sub_self]; simpa using hε⟩
  refine ⟨δ, hδ, fun L hL Ri hRi Ro hRo o hf => ?_⟩
  obtain ⟨g, hg, hd⟩ := H L hL (Ri, o, Ro) hRi hRo hf
  exact ⟨g, hg.1, hg.2, hd⟩

/-! ## Finitely many points -/

/-- The shadow of the hull is the hull of the shadows. -/
theorem shadow_hull {n : ℕ} (v : Fin n → ℝ³) (R : M₃) :
    { proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (Set.range v) } = convexHull ℝ (Set.range fun j => sh R (v j)) := by
  let f : ℝ³ →ₗ[ℝ] ℝ² :=
    { toFun := sh R
      map_add' := Robust.sh_add_right R
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [Robust.sh_eq] <;> ring }
  have h := f.image_convexHull (Set.range v)
  rw [← Set.range_comp] at h
  exact h

theorem fitsItself_hull_iff {n : ℕ} {v : Fin n → ℝ³} {Ri Ro : M₃} {o : ℝ²} :
    FitsItself (convexHull ℝ (Set.range v)) Ri o Ro ↔ ShadowFits v Ri o Ro := by
  rw [FitsItself, shadow_hull]
  constructor
  · exact fun h i => h ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 : sh Ri x ∈ convexHull ℝ (Set.range fun j => sh Ri (v j)) := by rw [← shadow_hull]; exact ⟨x, hx, rfl⟩
    have h2 : convexHull ℝ (Set.range fun j => sh Ri (v j)) ⊆
        (fun y => o + y) ⁻¹' convexHull ℝ (Set.range fun j => sh Ro (v j)) := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).translate_preimage_right o)
      rintro _ ⟨j, rfl⟩
      exact h j
    exact h2 h1

/-- If corresponding points are close, then so are the hulls. -/
theorem areWithin_hull {n : ℕ} {v w : Fin n → ℝ³} {δ : ℝ} (h : ∀ i, ‖w i - v i‖ < δ) :
    AreWithin δ (convexHull ℝ (Set.range v)) (convexHull ℝ (Set.range w)) := by
  have key : ∀ v w : Fin n → ℝ³, (∀ i, dist (v i) (w i) < δ) →
      ∀ x ∈ convexHull ℝ (Set.range v), ∃ y ∈ convexHull ℝ (Set.range w), dist x y < δ := by
    intro v w h x hx
    refine Metric.mem_thickening_iff.1 (convexHull_min ?_ ((convex_convexHull ℝ (Set.range w)).thickening δ) hx)
    rintro _ ⟨i, rfl⟩
    exact Metric.mem_thickening_iff.2 ⟨w i, subset_convexHull ℝ _ ⟨i, rfl⟩, h i⟩
  refine ⟨key v w fun i => by rw [dist_comm, dist_eq_norm]; exact h i, fun y hy => ?_⟩
  obtain ⟨x, hx, hd⟩ := key w v (fun i => by rw [dist_eq_norm]; exact h i) y hy
  exact ⟨x, hx, by rwa [dist_comm]⟩

theorem fitsNearSymmetryBoundNearbySolids : FitsNearSymmetryBoundNearbySolids := by
  intro n v ε h
  obtain ⟨δ, hδ, H⟩ := exists_radius_fits_mem ((Set.finite_range v).isCompact_convexHull ℝ)
    (isOpen_nearPoses {g | g ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)} ε) fun p h1 h2 hf => by
        obtain ⟨g, hg, hb, hd⟩ := h _ h1 _ h2 _ (fitsItself_hull_iff.1 hf)
        exact ⟨g, ⟨hg, hb⟩, hd⟩
  refine ⟨δ, hδ, fun L hL Ri hRi Ro hRo o hf => ?_⟩
  obtain ⟨g, hg, hd⟩ := H L hL (Ri, o, Ro) hRi hRo hf
  exact ⟨g, hg.1, hg.2, hd⟩

end MinimalityExtra
