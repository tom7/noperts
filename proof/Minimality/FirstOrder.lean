module

public import Minimality.Basic
public import Rupert.Local
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
# L1: a strictly inward first-order motion gives a passage

Lemma 1 (step 1 of `minimality.md`), in the standard view.  `K = convexHull ℝ V`,
`S = proj_xy '' K` is the shadow.  A first-order motion `(ω, τ)` is
*strictly inward* (`FirstOrderInward`) if its screen velocity at every point
`v ∈ V` points strictly into `S` at `proj_xy v`.  For points projecting into
`interior S` this is automatic (`isInwardAt_of_mem_interior`), so the
condition only concerns the points projecting to the boundary of `S`
(`firstOrderInward_iff_frontier`); `V` need not consist of vertices only.

The rotation curve `R_s` is arbitrary as long as `R 0 = 1` and `R' 0 = [ω]×`
entrywise (`eventually_innerShadow_subset`), e.g. `R_s = exp(s[ω]×)`; for the
passages themselves we use the Cayley curve
`rotCurve ω s`, the rational rotation with Cayley vector `(s/2)ω`, which is in
`SO(3)` for every `s` (same formula as `Noperts.cayleyMatrix`).
-/

namespace Minimality

open scoped RealInnerProductSpace Matrix Topology
open Filter

/-- The first-order motion `(ω, τ)` moves every point of `V` strictly into
the standard-view shadow `proj_xy '' conv V`. -/
def FirstOrderInward (V : Finset ℝ³) (ω τ : ℝ³) : Prop :=
  ∀ v ∈ V, IsInwardAt (proj_xy '' convexHull ℝ (V : Set ℝ³)) (proj_xy v) (screenVel ω τ v)

/-- **Lemma 1 (analytic core).** Points of a convex set moving with a
one-sided first derivative that is strictly inward at time `0` are eventually
in the interior, uniformly over a finite family. -/
theorem eventually_forall_mem_interior {ι : Type*} (s : Finset ι) {S : Set ℝ²}
    (hS : Convex ℝ S) (φ : ι → ℝ → ℝ²) (d : ι → ℝ²)
    (h0 : ∀ i ∈ s, φ i 0 ∈ closure S)
    (hderiv : ∀ i ∈ s, HasDerivWithinAt (φ i) (d i) (Set.Ici 0) 0)
    (hin : ∀ i ∈ s, IsInwardAt S (φ i 0) (d i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ s, φ i t ∈ interior S := by
  rw [eventually_all_finset]
  intro i hi
  obtain ⟨ε, hε, hεin⟩ := hin i hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hεin
  have hlo := (hasDerivWithinAt_iff_isLittleO.mp (hderiv i hi)).def
    (show 0 < r / (2 * ε) by positivity)
  have hlo' := nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self hlo
  filter_upwards [hlo', Ioo_mem_nhdsGT hε] with t ht htε
  obtain ⟨ht0, htε⟩ := htε
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos ht0] at ht
  set e := φ i t - φ i 0 - t • d i with he
  set y := φ i 0 + ε • d i + (ε / t) • e with hy
  have hyin : y ∈ interior S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc ε / t * ‖e‖ ≤ ε / t * (r / (2 * ε) * t) := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith)
  have hcomb : (1 - t / ε) • φ i 0 + (t / ε) • y = φ i t := by
    have h1 : t / ε * (ε / t) = 1 := by field_simp
    rw [hy, he, smul_add, smul_add, smul_smul, smul_smul, h1, div_mul_cancel₀ _ hε.ne', one_smul]
    module
  rw [← hcomb]
  exact hS.combo_closure_interior_mem_interior (h0 i hi) hyin
    (by rw [sub_nonneg, div_le_one hε]; exact htε.le) (div_pos ht0 hε) (by ring)

/-- The screen trajectory of a point under a matrix curve has the screen
velocity as derivative. -/
private theorem hasDerivAt_proj_curve (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) (A i j) 0) (v : ℝ³) :
    HasDerivAt (fun s => proj_xy ((R s).toEuclideanLin v)) (proj_xy (A.toEuclideanLin v)) 0 := by
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => R s k 0 * v 0 + R s k 1 * v 1 + R s k 2 * v 2)
      (A k 0 * v 0 + A k 1 * v 1 + A k 2 * v 2) 0 := fun k =>
    (((hR k 0).mul_const _).add ((hR k 1).mul_const _)).add ((hR k 2).mul_const _)
  have h := ((hk 0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hk 1).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hfun : (fun s => proj_xy ((R s).toEuclideanLin v)) =
      (fun s => (R s 0 0 * v 0 + R s 0 1 * v 1 + R s 0 2 * v 2) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (fun s => (R s 1 0 * v 0 + R s 1 1 * v 1 + R s 1 2 * v 2) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    funext s
    ext i
    fin_cases i <;> simp [proj_xy, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hval : proj_xy (A.toEuclideanLin v) =
      (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (A 1 0 * v 0 + A 1 1 * v 1 + A 1 2 * v 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [proj_xy, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  rw [hfun, hval]
  exact h

/-- The inner shadow of a hull is the hull of the inner shadow of the points. -/
private theorem innerShadow_convexHull (R : Matrix (Fin 3) (Fin 3) ℝ) (o : ℝ²) (V : Set ℝ³) :
    innerShadow R o (convexHull ℝ V) =
      convexHull ℝ ((fun p => o + proj_xy (R.toEuclideanLin p)) '' V) := by
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² o).toAffineMap.comp
    (projL ∘ₗ R.toEuclideanLin).toAffineMap
  have hf : ∀ p, f p = o + proj_xy (R.toEuclideanLin p) := fun p => by
    simp [f, projL_apply, vadd_eq_add]
  have hfe : (f : ℝ³ → ℝ²) = fun p => o + proj_xy (R.toEuclideanLin p) := funext hf
  rw [← hfe, ← f.image_convexHull, hfe]
  rfl

/-- **Lemma 1.** If `(ω, τ)` is strictly inward, then for every curve of
matrices `R` with `R 0 = 1` and `R' 0 = [ω]×` (entrywise), and all small
`s > 0`, the shadow of `R_s K + sτ` lies in the interior of the shadow of `K`:
`P(R_s K + sτ) ⊆ int P(K)`. -/
theorem eventually_innerShadow_subset (V : Finset ℝ³) (ω τ : ℝ³)
    (h : FirstOrderInward V ω τ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hR0 : R 0 = 1)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) (crossMatrix ω i j) 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      innerShadow (R s) (s • proj_xy τ) (convexHull ℝ (V : Set ℝ³)) ⊆
        interior (outerShadow 1 (convexHull ℝ (V : Set ℝ³))) := by
  rw [outerShadow_one]
  set S := proj_xy '' convexHull ℝ (V : Set ℝ³) with hSdef
  have hS : Convex ℝ S := by
    rw [hSdef, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hev := eventually_forall_mem_interior V hS
    (fun v s => s • proj_xy τ + proj_xy ((R s).toEuclideanLin v)) (fun v => screenVel ω τ v)
    (fun v hv => subset_closure ⟨v, subset_convexHull ℝ _ hv, by simp [hR0]⟩)
    (fun v _ => by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const (proj_xy τ)).add
        (hasDerivAt_proj_curve R (crossMatrix ω) hR v)
      have hval : screenVel ω τ v = (1 : ℝ) • proj_xy τ + proj_xy ((crossMatrix ω).toEuclideanLin v) := by
        simp [screenVel, proj_xy_add', add_comm]
      rw [hval]
      exact this.hasDerivWithinAt)
    (fun v hv => by simpa [hR0] using h v hv)
  filter_upwards [hev] with s hs
  rw [innerShadow_convexHull]
  refine convexHull_min ?_ hS.interior
  rintro _ ⟨v, hv, rfl⟩
  exact hs v hv

/-- Denominator of the Cayley rotation. -/
def cayleyDen (v : ℝ³) : ℝ := 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private theorem cayleyDen_pos (v : ℝ³) : 0 < cayleyDen v := by unfold cayleyDen; positivity

/-- The Cayley rotation with Cayley vector `v` (the unit quaternion
proportional to `(1, v)`); the same matrix as `Noperts.cayleyMatrix`. -/
noncomputable def cayley (v : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) / cayleyDen v, 2 * (v 0 * v 1 - v 2) / cayleyDen v,
      2 * (v 0 * v 2 + v 1) / cayleyDen v;
     2 * (v 0 * v 1 + v 2) / cayleyDen v, (1 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) / cayleyDen v,
      2 * (v 1 * v 2 - v 0) / cayleyDen v;
     2 * (v 0 * v 2 - v 1) / cayleyDen v, 2 * (v 1 * v 2 + v 0) / cayleyDen v,
      (1 - v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2) / cayleyDen v]

/-- A rotation curve through the identity with angular velocity `ω`. -/
noncomputable def rotCurve (ω : ℝ³) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cayley ((s / 2) • ω)

private theorem cayley_mem_SO3 (v : ℝ³) : cayley v ∈ SO3 := by
  have hd := (cayleyDen_pos v).ne'
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cayley, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;>
      simp only [cayleyDen] <;> ring
  · simp [cayley, Matrix.det_fin_three]
    field_simp
    simp only [cayleyDen]
    ring

private theorem rotCurve_zero (ω : ℝ³) : rotCurve ω 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotCurve, cayley, cayleyDen]

/-- A rational function `c + (s a + s² b) / (1 + s² q)` has derivative `a`
at `0`. -/
private theorem hasDerivAt_rat_aux (a b c q : ℝ) :
    HasDerivAt (fun s : ℝ => c + (s * a + s ^ 2 * b) / (1 + s ^ 2 * q)) a 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s * a + s ^ 2 * b) (1 * a + (2 * (0:ℝ) ^ 1 * 1) * b) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const a).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const b)
  have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * q) ((2 * (0:ℝ) ^ 1 * 1) * q) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const q).const_add 1
  have := (h1.div h2 (by simp)).const_add c
  exact this.congr_deriv (by simp)

/-- Entries of the Cayley curve: `δᵢⱼ + (s Aᵢⱼ + s² (A²)ᵢⱼ / 2) / (1 + s² |ω|²/4)`
with `A = [ω]×`. -/
private theorem rotCurve_apply (ω : ℝ³) (s : ℝ) (i j : Fin 3) :
    rotCurve ω s i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      (s * crossMatrix ω i j + s ^ 2 * ((crossMatrix ω * crossMatrix ω) i j / 2)) /
        (1 + s ^ 2 * ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)) := by
  have hd : (1 + s ^ 2 * ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [rotCurve, cayley, cayleyDen, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

private theorem hasDerivAt_rotCurve (ω : ℝ³) (i j : Fin 3) :
    HasDerivAt (fun s => rotCurve ω s i j) (crossMatrix ω i j) 0 := by
  have h := hasDerivAt_rat_aux (crossMatrix ω i j) ((crossMatrix ω * crossMatrix ω) i j / 2)
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)
  have hfun : (fun s => rotCurve ω s i j) = fun s : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      (s * crossMatrix ω i j + s ^ 2 * ((crossMatrix ω * crossMatrix ω) i j / 2)) /
        (1 + s ^ 2 * ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)) := funext fun s => rotCurve_apply ω s i j
  rw [hfun]
  exact h

/-- **Lemma 1 along the Cayley curve** (standard view): a strictly inward first-order motion gives a
passage with inner rotation `rotCurve ω s`, offset `s • Pτ` and outer rotation `1` for every small
`s > 0`. -/
theorem eventually_innerShadow_rotCurve_subset (V : Finset ℝ³) (ω τ : ℝ³)
    (h : FirstOrderInward V ω τ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      innerShadow (rotCurve ω s) (s • proj_xy τ) (convexHull ℝ (V : Set ℝ³)) ⊆
        interior (outerShadow 1 (convexHull ℝ (V : Set ℝ³))) :=
  eventually_innerShadow_subset V ω τ h (rotCurve ω) (rotCurve_zero ω) (hasDerivAt_rotCurve ω)

/-!
### Solids with an inward motion

`HasInwardMotion V` is the common conclusion of the first-order criteria: at some view there is a
strictly inward first-order motion.  It depends only on the hull and is invariant under
similarities (`hasInwardMotion_image_similarity`), and it gives passages arbitrarily close to the trivial position
(`HasInwardMotion.exists_passages_near`), in particular one passage (`HasInwardMotion.isRupert`).
-/

/-- `V` has a strictly inward first-order motion at the view of some rotation `Q`, i.e. in view
direction `Qᵀ ez`. -/
def HasInwardMotion (V : Finset ℝ³) : Prop :=
  ∃ Q ∈ SO3, ∃ ω τ : ℝ³, FirstOrderInward (V.image (Matrix.toEuclideanLin Q)) ω τ

/-- The shadow of a rotated hull. -/
private theorem innerShadow_image (R Q : Matrix (Fin 3) (Fin 3) ℝ) (o : ℝ²) (V : Finset ℝ³) :
    innerShadow R o (convexHull ℝ ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³)) =
      innerShadow (R * Q) o (convexHull ℝ (V : Set ℝ³)) := by
  rw [Finset.coe_image, ← Q.toEuclideanLin.image_convexHull]
  ext x
  simp [innerShadow, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem outerShadow_eq_innerShadow (R : Matrix (Fin 3) (Fin 3) ℝ) (S : Set ℝ³) :
    outerShadow R S = innerShadow R 0 S := by
  simp [outerShadow, innerShadow]

/-- **Passages near the trivial position.** If `V` has an inward motion, there is one outer
rotation `R₂` such that for every `ε > 0` some inner rotation, entrywise `ε`-close to `R₂`, and some
offset shorter than `ε` give a passage. -/
theorem HasInwardMotion.exists_passages_near {V : Finset ℝ³} (h : HasInwardMotion V) :
    ∃ R₂ ∈ SO3, ∀ ε > (0 : ℝ), ∃ R₁ ∈ SO3, ∃ o : ℝ²,
      (∀ i j, |R₁ i j - R₂ i j| < ε) ∧ ‖o‖ < ε ∧
      innerShadow R₁ o (convexHull ℝ (V : Set ℝ³)) ⊆
        interior (outerShadow R₂ (convexHull ℝ (V : Set ℝ³))) := by
  obtain ⟨Q, hQ, ω, τ, hfo⟩ := h
  refine ⟨Q, hQ, fun ε hε => ?_⟩
  have hev := eventually_innerShadow_rotCurve_subset _ ω τ hfo
  have hcurve : ∀ i j, ∀ᶠ s in 𝓝[>] (0 : ℝ), |(rotCurve ω s * Q) i j - Q i j| < ε := by
    intro i j
    have hc : ContinuousAt (fun s => |(rotCurve ω s * Q) i j - Q i j|) 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      have hk := fun k => (hasDerivAt_rotCurve ω i k).continuousAt
      exact ((((hk 0).mul_const _).add ((hk 1).mul_const _)).add ((hk 2).mul_const _)
        |>.sub_const _).abs
    exact nhdsWithin_le_nhds (hc.eventually_lt_const (by simpa [rotCurve_zero] using hε))
  have hoff : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖s • proj_xy τ‖ < ε := by
    have hc : ContinuousAt (fun s : ℝ => ‖s • proj_xy τ‖) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hc.eventually_lt_const (by simpa using hε))
  obtain ⟨s, hs, hR, ho⟩ := (hev.and
    ((eventually_all.mpr fun i => eventually_all.mpr (hcurve i)).and hoff)).exists
  refine ⟨rotCurve ω s * Q, Submonoid.mul_mem _ (cayley_mem_SO3 _) hQ, s • proj_xy τ, hR, ho, ?_⟩
  rwa [outerShadow_eq_innerShadow, innerShadow_image, innerShadow_image, one_mul,
    ← outerShadow_eq_innerShadow] at hs

/-- **Lemma 1, Rupert form**: a solid with an inward motion is locally Rupert. -/
theorem HasInwardMotion.isLocallyRupert {V : Finset ℝ³} (h : HasInwardMotion V) :
    IsLocallyRupert V := by
  obtain ⟨R₂, hR₂, hnear⟩ := h.exists_passages_near
  intro ε hε
  obtain ⟨R₁, hR₁, o, hR, ho, hsub⟩ := hnear ε hε
  exact ⟨R₁, hR₁, o, R₂, hR₂, hR, ho, hsub⟩

/-- A solid with an inward motion is Rupert. -/
theorem HasInwardMotion.isRupert {V : Finset ℝ³} (h : HasInwardMotion V) : IsRupert V :=
  h.isLocallyRupert.isRupert

/-- A strictly inward first-order motion at the view of a rotation `Q`. -/
theorem hasInwardMotion_of_firstOrderInward_image (V : Finset ℝ³) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ SO3) (ω τ : ℝ³) (h : FirstOrderInward (V.image Q.toEuclideanLin) ω τ) :
    HasInwardMotion V :=
  ⟨Q, hQ, ω, τ, h⟩

/-- Having an inward motion is invariant under rotating the points (converse direction of
`hasInwardMotion_image_rotation`). -/
theorem hasInwardMotion_of_hasInwardMotion_image_rotation (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ SO3) (V : Finset ℝ³) (h : HasInwardMotion (V.image R.toEuclideanLin)) :
    HasInwardMotion V := by
  obtain ⟨Q, hQ, ω, τ, hfo⟩ := h
  refine ⟨Q * R, Submonoid.mul_mem _ hQ hR, ω, τ, ?_⟩
  rwa [Finset.image_image, show (Q.toEuclideanLin ∘ R.toEuclideanLin) = (Q * R).toEuclideanLin by
    funext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]] at hfo

/-- A strictly inward direction stays strictly inward for a smaller step. -/
private theorem step_mem_interior {S : Set ℝ²} (hS : Convex ℝ S) {p d : ℝ²} (hp : p ∈ S)
    {ε δ : ℝ} (hin : p + ε • d ∈ interior S) (hδ : 0 < δ) (hle : δ ≤ ε) :
    p + δ • d ∈ interior S := by
  have hε : 0 < ε := hδ.trans_le hle
  have h := hS.combo_self_interior_mem_interior hp hin
    (sub_nonneg.mpr ((div_le_one hε).mpr hle)) (div_pos hδ hε) (sub_add_cancel 1 (δ / ε))
  convert h using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hε.ne', sub_smul, one_smul]
  abel

/-- A motion that is strictly inward at `V` is strictly inward at every point of `conv V`. -/
theorem FirstOrderInward.isInwardAt_of_mem_convexHull {V : Finset ℝ³} {ω τ : ℝ³}
    (h : FirstOrderInward V ω τ) {x : ℝ³} (hx : x ∈ convexHull ℝ (V : Set ℝ³)) :
    IsInwardAt (proj_xy '' convexHull ℝ (V : Set ℝ³)) (proj_xy x) (screenVel ω τ x) := by
  set S := proj_xy '' convexHull ℝ (V : Set ℝ³) with hSdef
  have hS : Convex ℝ S := by
    rw [hSdef, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  -- one step length for all points of `V`
  have hstep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, proj_xy v + ε • screenVel ω τ v ∈ interior S := by
    rw [eventually_all_finset]
    intro v hv
    obtain ⟨ε, hε, hin⟩ := h v hv
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact step_mem_interior hS ⟨v, subset_convexHull ℝ _ hv, rfl⟩ hin hδ.1 hδ.2.le
  obtain ⟨ε, hε, hpos⟩ := (hstep.and self_mem_nhdsWithin).exists
  refine ⟨ε, hpos, ?_⟩
  -- the step is an affine map of the point
  let L : ℝ³ →ₗ[ℝ] ℝ² := projL + ε • (projL ∘ₗ (crossMatrix ω).toEuclideanLin)
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (ε • proj_xy τ)).toAffineMap.comp L.toAffineMap
  have hf : ∀ y, f y = proj_xy y + ε • screenVel ω τ y := fun y => by
    simp only [f, L, AffineMap.comp_apply, LinearMap.coe_toAffineMap, AffineEquiv.coe_toAffineMap,
      AffineEquiv.constVAdd_apply, vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, projL_apply, screenVel, proj_xy_add', smul_add]
    abel
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ f ⁻¹' interior S :=
    convexHull_min (fun v hv => by simpa [hf] using hε v hv) (hS.interior.affine_preimage f)
  simpa [hf] using hsub hx

/-- `HasInwardMotion V` depends only on `convexHull ℝ V`. -/
theorem hasInwardMotion_congr_hull {V V' : Finset ℝ³}
    (h : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (V' : Set ℝ³)) :
    HasInwardMotion V ↔ HasInwardMotion V' := by
  suffices key : ∀ {V V' : Finset ℝ³}, convexHull ℝ (V : Set ℝ³) = convexHull ℝ (V' : Set ℝ³) →
      HasInwardMotion V → HasInwardMotion V' from ⟨key h, key h.symm⟩
  rintro V V' h ⟨Q, hQ, ω, τ, hfo⟩
  have himg : convexHull ℝ ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ ((V'.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) := by
    rw [Finset.coe_image, Finset.coe_image, ← Q.toEuclideanLin.image_convexHull,
      ← Q.toEuclideanLin.image_convexHull, h]
  refine ⟨Q, hQ, ω, τ, fun v hv => ?_⟩
  rw [← himg]
  exact hfo.isInwardAt_of_mem_convexHull (himg ▸ subset_convexHull ℝ _ hv)

/-- `hasInwardMotion_congr_hull`, one direction. -/
theorem hasInwardMotion_of_convexHull_eq {V W : Finset ℝ³}
    (h : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (W : Set ℝ³)) (hV : HasInwardMotion V) :
    HasInwardMotion W :=
  (hasInwardMotion_congr_hull h).1 hV

/-- Having an inward motion is invariant under translating the points: the offset velocity changes
by `-ω × Qc`. -/
theorem hasInwardMotion_of_hasInwardMotion_image_add (c : ℝ³) (V : Finset ℝ³)
    (h : HasInwardMotion (V.image (c + ·))) : HasInwardMotion V := by
  obtain ⟨Q, hQ, ω, τ, hfo⟩ := h
  set c' := Q.toEuclideanLin c with hc'
  refine ⟨Q, hQ, ω, τ + (crossMatrix ω).toEuclideanLin c', fun y hy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨ε, hε, hin⟩ := hfo (Q.toEuclideanLin (c + v))
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))
  refine ⟨ε, hε, ?_⟩
  set S := proj_xy '' convexHull ℝ ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) with hSdef
  -- the shadow of the translate is the translate of the shadow
  have himg : proj_xy '' convexHull ℝ
      (((V.image (c + ·)).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
        (Homeomorph.addRight (proj_xy c')) '' S := by
    have hset : (((V.image (c + ·)).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
        (AffineEquiv.constVAdd ℝ ℝ³ c').toAffineMap '' (V.image Q.toEuclideanLin : Finset ℝ³) := by
      simp only [Finset.coe_image, Set.image_image]
      exact Set.image_congr fun x _ => by simp [hc']
    rw [hset, ← AffineMap.image_convexHull, hSdef, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => by simp [proj_xy_add', add_comm]
  rw [himg, ← (Homeomorph.addRight (proj_xy c')).image_interior] at hin
  obtain ⟨q, hq, hqe⟩ := hin
  have : q = proj_xy (Q.toEuclideanLin v) + ε • screenVel ω
      (τ + (crossMatrix ω).toEuclideanLin c') (Q.toEuclideanLin v) := by
    have hqe' : q + proj_xy c' = proj_xy (Q.toEuclideanLin (c + v)) +
      ε • screenVel ω τ (Q.toEuclideanLin (c + v)) := hqe
    rw [← add_right_cancel_iff (a := proj_xy c'), hqe']
    simp only [screenVel, map_add, proj_xy_add', ← hc', smul_add]
    abel
  exact this ▸ hq

/-- A point that moves strictly inwards still does so after `x ↦ c + s • x`, `s ≠ 0`. -/
private theorem isInwardAt_homothety {S : Set ℝ²} {p d c : ℝ²} {s : ℝ} (hs : s ≠ 0) (h : IsInwardAt S p d) :
    IsInwardAt ((fun x => c + s • x) '' S) (c + s • p) (s • d) := by
  obtain ⟨ε, hε, hin⟩ := h
  refine ⟨ε, hε, ?_⟩
  let f : ℝ² ≃ₜ ℝ² := (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft c)
  have hf : (fun x => c + s • x) = f := by funext x; simp [f]
  rw [hf, ← f.image_interior]
  refine ⟨_, hin, ?_⟩
  rw [← hf]
  simp only [smul_add, smul_smul, mul_comm s ε]
  abel

/-- An inward motion survives a rotation, a shift and a nonzero scaling (also a negative one). -/
private theorem hasInwardMotion_image_similarity_rotation (c : ℝ³) (s : ℝ) (hs : s ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => c + s • M.toEuclideanLin x) := by
  obtain ⟨Q, hQ, ω, τ, hF⟩ := h
  have hMM : M.transpose * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hMt : M.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simpa using hMM, by simpa using (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2⟩
  set Q' := Q * M.transpose with hQ'
  set c' : ℝ³ := Q'.toEuclideanLin c with hc'
  have key : ∀ x : ℝ³, Q'.toEuclideanLin (c + s • M.toEuclideanLin x) = c' + s • Q.toEuclideanLin x := by
    intro x
    rw [map_add, map_smul, hc']
    congr 2
    simp only [hQ', Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hMM, mul_one]
  have hP : ∀ y : ℝ³, proj_xy (c' + s • y) = proj_xy c' + s • proj_xy y := by
    intro y; ext i; fin_cases i <;> simp [proj_xy]
  have hset : ((V.image fun x => c + s • M.toEuclideanLin x).image Q'.toEuclideanLin : Finset ℝ³) =
      (V.image Q.toEuclideanLin).image fun y => c' + s • y := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => key x
  have hhull : proj_xy '' convexHull ℝ (((V.image Q.toEuclideanLin).image fun y => c' + s • y : Finset ℝ³) : Set ℝ³) =
      (fun p => proj_xy c' + s • p) '' (proj_xy '' convexHull ℝ ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³)) := by
    let g : ℝ³ →ᵃ[ℝ] ℝ³ := (AffineEquiv.constVAdd ℝ ℝ³ c').toAffineMap.comp (s • LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³).toAffineMap
    have hg : (fun y : ℝ³ => c' + s • y) = g := by funext y; simp [g]
    rw [Finset.coe_image, hg, ← g.image_convexHull, ← hg, Set.image_image, Set.image_image]
    simp only [hP]
  refine ⟨Q', mul_mem hQ hMt, ω, s • τ - (crossMatrix ω).toEuclideanLin c', ?_⟩
  rw [hset]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rw [hhull, hP]
  have hv : screenVel ω (s • τ - (crossMatrix ω).toEuclideanLin c') (c' + s • x) = s • screenVel ω τ x := by
    have : (crossMatrix ω).toEuclideanLin (c' + s • x) + (s • τ - (crossMatrix ω).toEuclideanLin c') =
        s • ((crossMatrix ω).toEuclideanLin x + τ) := by
      rw [map_add, map_smul, smul_add]; abel
    rw [screenVel, this, screenVel]
    exact projL.map_smul s _
  rw [hv]
  exact isInwardAt_homothety hs (hF x hx)

/-- **Having an inward motion is invariant under similarities** `x ↦ c + s M x` (`s ≠ 0`, `M` orthogonal). -/
theorem hasInwardMotion_image_similarity (c : ℝ³) (s : ℝ) (hs : s ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => c + s • M.toEuclideanLin x) := by
  -- `s M = (s det M) (det M · M)`, and `det M · M` is a rotation
  have hdet : M.det * M.det = 1 := by
    simpa using congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM)
  have hrot : M.det • M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · simp [smul_smul, hdet,
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM]
    · rw [Matrix.det_smul, Fintype.card_fin]
      linear_combination (M.det * M.det + 1) * hdet
  have := hasInwardMotion_image_similarity_rotation c (s * M.det)
    (mul_ne_zero hs (left_ne_zero_of_mul_eq_one hdet)) _ hrot V h
  simpa [smul_smul, mul_assoc, hdet] using this

/-- Having an inward motion is invariant under a nonzero scaling. -/
theorem hasInwardMotion_image_smul (t : ℝ) (ht : t ≠ 0) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => t • x) := by
  simpa [Matrix.toLpLin_apply] using
    hasInwardMotion_image_similarity 0 t ht 1 (Submonoid.one_mem _) V h

/-- Having an inward motion is invariant under translation. -/
theorem hasInwardMotion_image_add (c : ℝ³) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => c + x) := by
  simpa [Matrix.toLpLin_apply] using
    hasInwardMotion_image_similarity c 1 one_ne_zero 1 (Submonoid.one_mem _) V h

/-- Having an inward motion is invariant under rotating the points. -/
theorem hasInwardMotion_image_rotation (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image Q.toEuclideanLin) := by
  simpa using hasInwardMotion_image_similarity 0 1 one_ne_zero Q hQ.1 V h

/-!
### First-order noperts
-/

/-- A *first-order nopert*: a finite set of points that do not all lie in one plane and whose convex
hull has no inward motion. Every nopert, and every local nopert, is a first-order nopert. -/
def IsFirstOrderNopert (V : Finset ℝ³) : Prop :=
  ¬ Coplanar ℝ (V : Set ℝ³) ∧ ¬ HasInwardMotion V

/-- Every local nopert is a first-order nopert. -/
theorem _root_.IsLocalNopert.isFirstOrderNopert {V : Finset ℝ³} (h : IsLocalNopert V) :
    IsFirstOrderNopert V :=
  ⟨h.1, fun hV => h.2 hV.isLocallyRupert⟩

/-- The convex hull of a first-order nopert has nonempty interior. -/
theorem IsFirstOrderNopert.interior_nonempty {V : Finset ℝ³} (h : IsFirstOrderNopert V) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty :=
  (not_coplanar_iff_interior_convexHull_nonempty _).mp h.1

/-- `IsFirstOrderNopert` in terms of the interior of the hull, as `isLocalNopert_iff`. -/
theorem isFirstOrderNopert_iff (V : Finset ℝ³) :
    IsFirstOrderNopert V ↔
      (interior (convexHull ℝ (V : Set ℝ³))).Nonempty ∧ ¬ HasInwardMotion V := by
  rw [IsFirstOrderNopert, not_coplanar_iff_interior_convexHull_nonempty]

end Minimality

end
