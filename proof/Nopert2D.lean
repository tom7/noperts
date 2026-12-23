module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct
public import MainTheorem
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import NopertND

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Finset

/-- Projects a 2D vector onto the line at angle `θ`. -/
noncomputable def proj_angle (θ : ℝ) (v : ℝ²) : ℝ :=
  v 0 * Real.cos θ - v 1 * Real.sin θ

/-- The Rupert Property for a convex polygon given as a finite set of
    vertices. (These statements and proofs work on point sets, but
    we take the convex polygon to be the point set's convex hull.) -/
noncomputable def IsRupert2D (vertices : Finset ℝ²) : Prop :=
   ∃ (θ_inner dy θ_outer : ℝ),
   let hull := convexHull ℝ vertices
   let inner_shadow := { dy + proj_angle θ_inner p | p ∈ hull }
   let outer_shadow := { proj_angle θ_outer p | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

def IsNopert2D (V : Finset ℝ²) : Prop :=
  ¬ Collinear ℝ (V : Set ℝ²) ∧ ¬ IsRupert2D V

/-- A planar set affinely spans the plane iff it is not collinear. -/
theorem affineSpan_eq_top_iff_not_collinear {S : Set ℝ²} :
    affineSpan ℝ S = ⊤ ↔ ¬ Collinear ℝ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [collinear_empty]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne,
    collinear_iff_finrank_le_one, not_le]
  have h2 := Submodule.finrank_le (vectorSpan ℝ S)
  rw [finrank_euclideanSpace_fin] at h2
  constructor
  · intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin]
    norm_num
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    omega

/-- The rotation of the plane whose first coordinate is `proj_angle θ`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot2_mem (θ : ℝ) : rot2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rot2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · rw [rot2, Matrix.det_fin_two_of]
    linarith

/-- Every rotation of the plane is a rotation by some angle. -/
theorem exists_eq_rot2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : ∃ θ, R = rot2 θ := by
  obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hR
  rw [Matrix.mem_orthogonalGroup_iff] at horth
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun horth 0) 0
  have h01 := congrFun (congrFun horth 0) 1
  have h11 := congrFun (congrFun horth 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  -- the first row is a unit vector, so it is `(cos θ, -sin θ)`
  let z : ℂ := ⟨R 0 0, -R 0 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hc : Real.cos z.arg = R 0 0 := by rw [Complex.cos_arg hz0, hz, div_one]
  have hs : Real.sin z.arg = -R 0 1 := by rw [Complex.sin_arg, hz, div_one]
  refine ⟨z.arg, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2, hc, hs]
  · linear_combination (-R 1 0) * h00 + R 0 0 * h01 - R 0 1 * hdet
  · linear_combination (-R 1 1) * h00 + R 0 1 * h01 + R 0 0 * hdet

/-- One-dimensional Euclidean space is the real line. -/
noncomputable def lineHomeo : EuclideanSpace ℝ (Fin (2 - 1)) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

theorem lineHomeo_proj (θ : ℝ) (p : ℝ²) :
    lineHomeo (NopertND.proj ((rot2 θ).toEuclideanLin p)) = proj_angle θ p := by
  change (rot2 θ).toEuclideanLin p 0 = _
  simp [rot2, proj_angle, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  ring

/-- For given angles and offset, the shadow containments in `IsRupert2D` and
`IsRupertND` agree. -/
theorem passage2D_iff (V : Finset ℝ²) (θᵢ θₒ : ℝ) (d : EuclideanSpace ℝ (Fin (2 - 1))) :
    ({x | ∃ p ∈ convexHull ℝ (V : Set ℝ²),
        d + NopertND.proj ((rot2 θᵢ).toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²),
        NopertND.proj ((rot2 θₒ).toEuclideanLin p) = x}) ↔
    {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²), lineHomeo d + proj_angle θᵢ p = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²), proj_angle θₒ p = x} := by
  have hadd : ∀ x y, lineHomeo (x + y) = lineHomeo x + lineHomeo y := fun _ _ => rfl
  have hin : {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²), lineHomeo d + proj_angle θᵢ p = x} =
      lineHomeo '' {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²),
        d + NopertND.proj ((rot2 θᵢ).toEuclideanLin p) = x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and, hadd, lineHomeo_proj]
  have hout : {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²), proj_angle θₒ p = x} =
      lineHomeo '' {x | ∃ p ∈ convexHull ℝ (V : Set ℝ²),
        NopertND.proj ((rot2 θₒ).toEuclideanLin p) = x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and, lineHomeo_proj]
  rw [hin, hout, ← Homeomorph.image_interior, Set.image_subset_image_iff lineHomeo.injective]

/-- The two-dimensional Rupert property is the `n = 2` case of the general
    one. -/
theorem isRupert2D_iff_isRupertND {V : Finset ℝ²} :
    IsRupert2D V ↔ NopertND.IsRupertND V := by
  constructor
  · rintro ⟨θᵢ, dy, θₒ, h⟩
    refine ⟨rot2 θᵢ, rot2_mem θᵢ, lineHomeo.symm dy, rot2 θₒ, rot2_mem θₒ, ?_⟩
    rw [passage2D_iff, Homeomorph.apply_symm_apply]
    exact h
  · rintro ⟨Rᵢ, hRᵢ, d, Rₒ, hRₒ, h⟩
    obtain ⟨θᵢ, rfl⟩ := exists_eq_rot2 hRᵢ
    obtain ⟨θₒ, rfl⟩ := exists_eq_rot2 hRₒ
    exact ⟨θᵢ, lineHomeo d, θₒ, (passage2D_iff V θᵢ θₒ d).mp h⟩

/-- `IsNopert2D` is the `n = 2` case of `IsNopertND`. -/
theorem isNopert2D_iff_isNopertND {V : Finset ℝ²} :
  IsNopert2D V ↔ NopertND.IsNopertND (n := 2) V := by
  rw [IsNopert2D, NopertND.IsNopertND, affineSpan_eq_top_iff_not_collinear,
      isRupert2D_iff_isRupertND]

-- def No2DNoperts : Prop := ¬ ∃ vs : Finset ℝ², IsNopert2D vs


/-- For a nonempty point set projected along θ, there exists a minimum
    and a maximum 1D point. -/
noncomputable def min_proj (V : Finset ℝ²) (hV : V.Nonempty) (θ : ℝ) : ℝ :=
  (V.image (proj_angle θ)).min' (hV.image _)

noncomputable def max_proj (V : Finset ℝ²) (hV : V.Nonempty) (θ : ℝ) : ℝ :=
  (V.image (proj_angle θ)).max' (hV.image _)

/-- And the width is defined as their difference. --/
noncomputable def width (V : Finset ℝ²) (hV : V.Nonempty) (θ : ℝ) : ℝ :=
  max_proj V hV θ - min_proj V hV θ

/-- Sanity check: For any polygon, the width as defined will be
    positive. --/
theorem polygonWidthPositive (V : Finset ℝ²) (hV1 : ¬ Collinear ℝ (V : Set ℝ²))
  (hV2 : V.Nonempty) :
  ∀ θ : ℝ, width V hV2 θ > 0 := by
  intro θ
  unfold width
  change 0 < max_proj V hV2 θ - min_proj V hV2 θ
  rw [sub_pos]
  by_contra h
  -- if ¬ min < max, then this would mean min = max because
  -- of the definitions of min and max. So every two points
  -- will have the same projection at θ.
  have h_const : ∀ p ∈ V, ∀ q ∈ V, proj_angle θ p = proj_angle θ q := by
    intro p hp q hq
    have hp_min : min_proj V hV2 θ ≤ proj_angle θ p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hq_max : proj_angle θ q ≤ max_proj V hV2 θ :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)
    have hq_min : min_proj V hV2 θ ≤ proj_angle θ q :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
    have hp_max : proj_angle θ p ≤ max_proj V hV2 θ :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
    linarith
  -- if they all have the same projection, they are collinear
  apply hV1
  -- to prove collinearity, we need a starting point and a
  -- vector (the line's direction)
  obtain ⟨p₀, hp₀⟩ := hV2
  rw [collinear_iff_of_mem hp₀]
  -- get rid of vector addition; just use addition
  simp only [vadd_eq_add]
  -- prove ∃ v; the vector is given by the angle
  use !₂[Real.sin θ, Real.cos θ]
  -- then for any other point in V
  intro p hp
  -- the projected points will be the same at this angle,
  -- by our hypothesis
  have hc := h_const p hp p₀ hp₀
  simp only [proj_angle] at hc
  have htrig := Real.sin_sq_add_cos_sq θ
  -- compute that scalar r from p₀
  use (p 0 - p₀ 0) * Real.sin θ + (p 1 - p₀ 1) * Real.cos θ
  ext i
  fin_cases i <;> simp
  · linear_combination (p₀.ofLp 0 - p.ofLp 0) * htrig + Real.cos θ * hc
  · linear_combination (p₀.ofLp 1 - p.ofLp 1) * htrig - Real.sin θ * hc

/-- proj_angle as a linear map. --/
noncomputable def proj_lin (θ : ℝ) : ℝ² →ₗ[ℝ] ℝ :=
  { toFun := proj_angle θ,
    map_add' x y := by simp [proj_angle]; ring,
    map_smul' c x := by simp [proj_angle]; ring, }

lemma exists_max_width (V : Finset ℝ²) (hV : V.Nonempty) :
    ∃ θ_outer : ℝ, ∀ θ : ℝ, width V hV θ ≤ width V hV θ_outer := by
  -- Write width as a finite sup minus a finite inf of continuous functions of θ.
  have h_eq : width V hV = fun θ =>
      V.sup' hV (fun v => proj_angle θ v) - V.inf' hV (fun v => proj_angle θ v) := by
    funext θ
    simp only [width, max_proj, min_proj, Finset.max'_eq_sup', Finset.min'_eq_inf',
      Finset.sup'_image, Finset.inf'_image]
    rfl
  -- 1. Continuity of width
  have h_proj_cont : ∀ v : ℝ², Continuous (fun θ => proj_angle θ v) := fun v =>
    (continuous_const.mul Real.continuous_cos).sub
    (continuous_const.mul Real.continuous_sin)
  have h_cont : Continuous (width V hV) := by
    rw [h_eq]
    exact (Continuous.finset_sup'_apply hV fun v _ => h_proj_cont v).sub
      (Continuous.finset_inf'_apply hV fun v _ => h_proj_cont v)
  -- 2. 2π-periodicity of width
  have h_per : Function.Periodic (width V hV) (2 * Real.pi) := by
    intro θ
    simp [h_eq, proj_angle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- 3. Maximize on [0, 2π]; every θ has the same width as some point there.
  have hT : 0 < 2 * Real.pi := by positivity
  obtain ⟨θ_outer, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) h_cont.continuousOn
  refine ⟨θ_outer, fun θ => ?_⟩
  obtain ⟨θ', hθ', heq⟩ := h_per.exists_mem_Ico₀ hT θ
  exact heq ▸ hmax (Set.Ico_subset_Icc_self hθ')

open Filter Topology in
/-- At a global maximum θₒ of the width (with positive width), the width
    is strictly smaller at every nearby angle θ ≠ θₒ. Proof sketch: the
    width at θ is `proj p - proj q` for some pair p, q. Pairs below the
    max at θₒ stay below nearby by continuity. A pair attaining the max
    at θₒ has projected difference `a cos θ - b sin θ` peaking at θₒ, so
    its derivative vanishes there, making it exactly `D cos (θ - θₒ)`. --/
lemma width_eventually_lt_of_max (V : Finset ℝ²) (hV : V.Nonempty) (θₒ : ℝ)
    (hmax : ∀ θ, width V hV θ ≤ width V hV θₒ) (hpos : 0 < width V hV θₒ) :
    ∀ᶠ θ in 𝓝[≠] θₒ, width V hV θ < width V hV θₒ := by
  set D := width V hV θₒ with hD
  -- Every pair's projected difference is bounded by the width.
  have h_pair_le : ∀ p ∈ V, ∀ q ∈ V, ∀ θ,
      proj_angle θ p - proj_angle θ q ≤ width V hV θ := by
    intro p hp q hq θ
    unfold width max_proj min_proj
    exact sub_le_sub (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp))
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq))
  -- Each pair is eventually strictly below D.
  have h_pair : ∀ p ∈ V, ∀ q ∈ V,
      ∀ᶠ θ in 𝓝[≠] θₒ, proj_angle θ p - proj_angle θ q < D := by
    intro p hp q hq
    set a := p 0 - q 0
    set b := p 1 - q 1
    let g : ℝ → ℝ := fun θ => a * Real.cos θ - b * Real.sin θ
    have hg : ∀ θ, proj_angle θ p - proj_angle θ q = g θ := by
      intro θ; simp only [proj_angle, g, a, b]; ring
    simp only [hg]
    have hg_le : ∀ θ, g θ ≤ D := fun θ => (hg θ ▸ h_pair_le p hp q hq θ).trans (hmax θ)
    rcases (hg_le θₒ).lt_or_eq with hlt | heq
    · have hcont : Continuous g :=
        (continuous_const.mul Real.continuous_cos).sub
        (continuous_const.mul Real.continuous_sin)
      exact nhdsWithin_le_nhds ((hcont.tendsto θₒ).eventually (gt_mem_nhds hlt))
    · -- g peaks at θₒ, so its derivative vanishes there.
      have hderiv : HasDerivAt g (a * -Real.sin θₒ - b * Real.cos θₒ) θₒ :=
        ((Real.hasDerivAt_cos θₒ).const_mul a).sub ((Real.hasDerivAt_sin θₒ).const_mul b)
      have hc : a * -Real.sin θₒ - b * Real.cos θₒ = 0 :=
        IsLocalMax.hasDerivAt_eq_zero
          (Filter.Eventually.of_forall fun θ => (hg_le θ).trans heq.ge) hderiv
      have heq' : a * Real.cos θₒ - b * Real.sin θₒ = D := heq
      -- Hence g θ = D cos (θ - θₒ).
      have hform : ∀ θ, g θ = D * Real.cos (θ - θₒ) := by
        intro θ
        obtain ⟨ψ, rfl⟩ : ∃ ψ, θ = θₒ + ψ := ⟨θ - θₒ, by ring⟩
        simp only [g, add_sub_cancel_left, Real.cos_add, Real.sin_add]
        linear_combination Real.cos ψ * heq' + Real.sin ψ * hc
      -- Within 2π of θₒ, cos (θ - θₒ) < 1 unless θ = θₒ.
      have hnear : ∀ᶠ θ in 𝓝 θₒ, θ ∈ Set.Ioo (θₒ - 2 * Real.pi) (θₒ + 2 * Real.pi) :=
        Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with θ hθ hne
      rw [hform]
      have hcos_ne : Real.cos (θ - θₒ) ≠ 1 := by
        rw [Ne, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])]
        exact sub_ne_zero.mpr hne
      exact mul_lt_of_lt_one_right hpos (lt_of_le_of_ne (Real.cos_le_one _) hcos_ne)
  have hall : ∀ᶠ θ in 𝓝[≠] θₒ, ∀ p ∈ V, ∀ q ∈ V, proj_angle θ p - proj_angle θ q < D :=
    (Filter.eventually_all_finset V).2 fun p hp =>
      (Filter.eventually_all_finset V).2 (h_pair p hp)
  -- At each θ, the width is realized by the argmax/argmin pair.
  filter_upwards [hall] with θ hθ
  obtain ⟨p, hp, hpe⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (V.image (proj_angle θ)) (hV.image _))
  obtain ⟨q, hq, hqe⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (V.image (proj_angle θ)) (hV.image _))
  have hw : width V hV θ = proj_angle θ p - proj_angle θ q := by
    simp only [width, max_proj, min_proj, hpe, hqe]
  rw [hw]
  exact hθ p hp q hq

/-- At a maximum-width angle θₒ, some other angle has strictly smaller width. --/
lemma exists_width_lt_of_max (V : Finset ℝ²) (hV : V.Nonempty) (θₒ : ℝ)
    (hmax : ∀ θ, width V hV θ ≤ width V hV θₒ) (hpos : 0 < width V hV θₒ) :
    ∃ θ, width V hV θ < width V hV θₒ :=
  (width_eventually_lt_of_max V hV θₒ hmax hpos).exists

/-- The projection of a convex polygon (convex hull of its nonempty points)
    onto the line at θ is the closed interval from min_proj to max_proj at
    that angle. --/
lemma proj_convexHull_eq_Icc (V : Finset ℝ²) (hV : V.Nonempty) (θ : ℝ) :
    { proj_angle θ p | p ∈ convexHull ℝ (V : Set ℝ²) } =
      Set.Icc (min_proj V hV θ) (max_proj V hV θ) := by
  change (proj_lin θ) '' (convexHull ℝ (V : Set ℝ²)) = _
  rw [LinearMap.image_convexHull]
  apply Set.Subset.antisymm
  · simp only [min_proj, max_proj]
    -- for hull ⊆ interval, every projected vertex lies in the interval
    -- and the interval is convex.
    apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv),
             Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)⟩
    · exact convex_Icc ((image (proj_angle θ) V).min' _)
        ((image (proj_angle θ) V).max' _)
  · -- for interval ⊆ hull, both endpoints are projections of vertices
    -- in V, and so the interval between them is in the hull because it
    -- is convex.
    obtain ⟨v_min, hv_min, h_min_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (V.image (proj_angle θ)) (hV.image _))
    obtain ⟨v_max, hv_max, h_max_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (V.image (proj_angle θ)) (hV.image _))
    have hmin : min_proj V hV θ ∈ convexHull ℝ ((proj_lin θ) '' (V : Set ℝ²)) :=
      subset_convexHull _ _ ⟨v_min, hv_min, h_min_eq⟩
    have hmax : max_proj V hV θ ∈ convexHull ℝ ((proj_lin θ) '' (V : Set ℝ²)) :=
      subset_convexHull _ _ ⟨v_max, hv_max, h_max_eq⟩
    exact (convex_convexHull ℝ _).ordConnected.out hmin hmax

theorem No2DNoperts (vs : Finset ℝ²) : ¬ IsNopert2D vs := by
  intro is_nopert
  have ⟨notc, notrup⟩ := is_nopert
  clear is_nopert
  have nonempty : vs.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    -- we have ↑∅ but we want ∅
    rw [Finset.coe_empty] at notc
    apply notc
    exact collinear_empty ℝ ℝ²
  have wpos : ∀ θ : ℝ, width vs nonempty θ > 0 :=
    polygonWidthPositive vs notc nonempty
  -- now show it is rupert to create the contradiction
  apply notrup
  -- choose outer angle to be the max
  obtain ⟨θₒ, hmax⟩ := exists_max_width vs nonempty
  -- now every other angle is ≤ it (hmax). For a polygon,
  -- there will be a nearby angle whose width is strictly
  -- less.
  obtain ⟨θᵢ, hwidth_lt⟩ := exists_width_lt_of_max vs nonempty θₒ hmax (wpos θₒ)
  set diff : ℝ := width vs nonempty θₒ - width vs nonempty θᵢ with hdiff
  have hdpos : diff > 0 := sub_pos.mpr hwidth_lt
  set dy : ℝ := (min_proj vs nonempty θₒ - min_proj vs nonempty θᵢ) + diff / 2
  use θᵢ, dy, θₒ
  intro hull inner_shadow outer_shadow
  subst hull inner_shadow outer_shadow
  have hicc_o := proj_convexHull_eq_Icc vs nonempty θₒ
  have hicc_i := proj_convexHull_eq_Icc vs nonempty θᵢ
  have hicc_i' :
    {x | ∃ p ∈ (convexHull ℝ) ↑vs, dy + proj_angle θᵢ p = x} =
    Set.Icc (dy + min_proj vs nonempty θᵢ) (dy + max_proj vs nonempty θᵢ) := by
    rw [← Set.image_const_add_Icc, ← hicc_i]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  clear hicc_i
  -- now rewrite the goal (inner ⊆ interior outer) as intervals
  rw [hicc_o, hicc_i']
  -- closed interval to open
  rw [interior_Icc]
  clear hicc_o hicc_i'
  intro x hx
  -- for each point x in the inner interval, it must be in the open outer
  -- x ∈ Set.Ioo (min_proj vs nonempty θₒ) (max_proj vs nonempty θₒ)
  have hdy : dy = min_proj vs nonempty θₒ - min_proj vs nonempty θᵢ + diff / 2 := rfl
  obtain hwₒ : width vs nonempty θₒ =
    max_proj vs nonempty θₒ - min_proj vs nonempty θₒ := rfl
  obtain hwᵢ : width vs nonempty θᵢ =
    max_proj vs nonempty θᵢ - min_proj vs nonempty θᵢ := rfl
  constructor
  · linarith [hx.1, hx.2]
  · linarith [hx.1, hx.2]

