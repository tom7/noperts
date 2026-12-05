module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct
public import MainTheorem
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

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
  sorry

