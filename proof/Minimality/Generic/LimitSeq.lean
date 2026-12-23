module

public import MathlibSubset
public import Minimality.Type16Limit
public import Minimality.LimitRim
public import Minimality.Tilt
public import Minimality.Type16NF
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

/-!
# LimitSeq (generic, statements): finite-certificate limit theorem and tie restoration

Statements of the generic limit tools (all proved in this file); nothing here is type-specific.

* `LabTest n`: a labelled test = a view (function of the shape `y : Fin n → ℝ³`) and a cyclic label sequence.
* `isRupert_or_hdn_of_cert_seq` (proved): Lemma 18.2 + 16.27' for finitely many tests; the conclusion
  is "Rupert, or an HDN at the view of one of the tests", i.e. `NoHDNAt` is needed only at the
  certificate's view, not at all named views.
* `exists_L_prescribed_ties`: near the identity the unimodular linear maps `L` realize
  every small prescribed values of `k` independent tie functionals `⟪L d_t, L u_t⟫`, uniformly in
  small perturbations of `(d_t, u_t)`.  One statement serves tie *restoration* (values 0; ≤ 2 ties in
  the paper, any number in the lemma) and tie *refinement* (values of prescribed signs; Theorem 24.2).
* `exists_seq_restore_ties`: a generic sequence `θ_j → θ` with `P(θ_j) ≠ 0` and `L_j → 1`
  such that the ties of the limit hold at `L_j ∘ shape θ_j` (generalizes the one-tie shear of
  Type29.Limit, `restore`).
* `isRupert_or_hdn_of_generic_cert`:
  the assembled "limit theorem": certificates at generic `L ∘ shape θ'` with the ties of `shape θ`
  give Rupert or an HDN at a certificate's view.

View covariance: a "view" `view : (Fin n → ℝ³) → ℝ³` is *covariant* if `view (L ∘ y) = L (view y)`
for every unimodular `L` (difference views, `planeLine` views, and their sign flips).  Then
`⟪L (y a - y b), view (L ∘ y)⟫ = ⟪L (y a - y b), L (view y)⟫ = ⟪(y a - y b), G (view y)⟫`, `G = Lᵀ L`.
-/

set_option linter.unusedVariables false

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Labelled tests -/

/-- A labelled test: a view as a function of the shape and a cyclic label sequence. -/
structure LabTest (n : ℕ) where
  k : ℕ
  [hk : NeZero k]
  view : (Fin n → ℝ³) → ℝ³
  lab : ZMod k → Fin n

attribute [instance] LabTest.hk

/-- Corner depths of the test's rim at the shape `y`. -/
noncomputable def LabTest.depth {n : ℕ} (T : LabTest n) (y : Fin n → ℝ³) : ZMod T.k → ℝ :=
  fun i => ⟪y (T.lab i), T.view y⟫

/-- Apply a linear map to every point of a shape. -/
def mapShape {n : ℕ} (L : ℝ³ →L[ℝ] ℝ³) (y : Fin n → ℝ³) : Fin n → ℝ³ := fun i => L (y i)

/-- A covariant view: unimodular linear maps act on it. -/
def CovView {n : ℕ} (view : (Fin n → ℝ³) → ℝ³) : Prop :=
  Continuous view ∧ ∀ (L : ℝ³ →L[ℝ] ℝ³) (y : Fin n → ℝ³), LinearMap.det (L : ℝ³ →ₗ[ℝ] ℝ³) = 1 →
    view (mapShape L y) = L (view y)

/-! ### The finite-certificate limit theorem -/

/-! ### Realizing prescribed tie values by unimodular maps -/

/-- Linear independence of the tie functionals `G ↦ ⟪d_t, G u_t⟫ + ⟪u_t, G d_t⟫` (the functional of
`G = Lᵀ L` on symmetric maps; Lemma 18.6 step 4 / 24.2). -/
def TieIndep {q : ℕ} (d u : Fin q → ℝ³) : Prop :=
  ∀ lam : Fin q → ℝ, (∀ G : ℝ³ →L[ℝ] ℝ³, ∑ t, lam t * (⟪d t, G (u t)⟫ + ⟪u t, G (d t)⟫) = 0) →
    lam = 0

/-! #### Proof of the core: open mapping for `L(K) = det(1+K)^(-1/3) • (1+K)` -/

noncomputable def detC (K : ℝ³ →L[ℝ] ℝ³) : ℝ := LinearMap.det (K : ℝ³ →ₗ[ℝ] ℝ³)

private theorem contDiff_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ 1 (fun M : ι → ι → ℝ => (Matrix.of M).det) := by
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ => ?_
  refine ContDiff.mul contDiff_const ?_
  refine contDiff_prod fun i _ => ?_
  exact (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp
    (contDiff_apply ℝ (fun _ : ι => ι → ℝ) (σ i))

private theorem contDiff_detC : ContDiff ℝ 1 detC := by
  let b := Module.finBasis ℝ ℝ³
  let T : (ℝ³ →L[ℝ] ℝ³) →ₗ[ℝ] (Fin (Module.finrank ℝ ℝ³) → Fin (Module.finrank ℝ ℝ³) → ℝ) :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (ContinuousLinearMap.coeLM ℝ)
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have h1 : ContDiff ℝ 1 T := (LinearMap.toContinuousLinearMap T).contDiff
  have h2 := contDiff_matrix_det.comp h1
  convert h2 using 1
  funext K
  have := LinearMap.det_toMatrix b (K : ℝ³ →ₗ[ℝ] ℝ³)
  simp only [detC, Function.comp, T]
  rw [← this]; rfl

/-- The tie functionals as a linear map `(ℝ³ →L ℝ³) → ℝ^q`. -/
noncomputable def tieΦ {q : ℕ} (d u : Fin q → ℝ³) : (ℝ³ →L[ℝ] ℝ³) →ₗ[ℝ] (Fin q → ℝ) where
  toFun G t := ⟪d t, G (u t)⟫ + ⟪u t, G (d t)⟫
  map_add' G H := by funext t; simp [inner_add_right]; ring
  map_smul' c G := by funext t; simp [inner_smul_right]; ring

private theorem tieΦ_surjective {q : ℕ} (d u : Fin q → ℝ³) (h : TieIndep d u) :
    Function.Surjective (tieΦ d u) := by
  rw [← LinearMap.dualMap_injective_iff]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have key : ∀ G, φ (tieΦ d u G) = 0 := fun G => by
    have := congrArg (fun ψ => ψ G) hφ
    simpa using this
  have hlam := h (fun t => φ (Pi.single t 1)) (by
    intro G
    have := key G
    have hx : tieΦ d u G = ∑ t, (tieΦ d u G t) • (Pi.single t (1:ℝ) : Fin q → ℝ) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [tieΦ]; ring)
  apply LinearMap.ext
  intro w
  have hx : w = ∑ t, (w t) • (Pi.single t (1:ℝ) : Fin q → ℝ) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp [congrFun hlam]

/-- Unimodular normalization of `1 + K`: `lamC K = det(1+K)^(-1/3)`. -/
noncomputable def lamC (K : ℝ³ →L[ℝ] ℝ³) : ℝ := (detC (1 + K)) ^ (-(1/3 : ℝ))

noncomputable def Lm (K : ℝ³ →L[ℝ] ℝ³) : ℝ³ →L[ℝ] ℝ³ := lamC K • (1 + K)

private theorem detC_one : detC (1 : ℝ³ →L[ℝ] ℝ³) = 1 := by simp [detC]

private theorem lamC_zero : lamC 0 = 1 := by simp [lamC, detC_one]

private theorem Lm_zero : Lm 0 = 1 := by simp [Lm, lamC_zero]

private theorem contDiffAt_lamC : ContDiffAt ℝ 1 lamC 0 := by
  have h1 : ContDiffAt ℝ 1 (fun K : ℝ³ →L[ℝ] ℝ³ => detC (1 + K)) 0 :=
    (contDiff_detC.comp (contDiff_const.add contDiff_id)).contDiffAt
  exact h1.rpow_const_of_ne (by simp [detC_one])

private theorem contDiffAt_Lm : ContDiffAt ℝ 1 Lm 0 := by
  unfold Lm
  exact contDiffAt_lamC.smul (contDiff_const.add contDiff_id).contDiffAt

private theorem det_Lm {K : ℝ³ →L[ℝ] ℝ³} (h : 0 < detC (1 + K)) :
    LinearMap.det (Lm K : ℝ³ →ₗ[ℝ] ℝ³) = 1 := by
  have : (Lm K : ℝ³ →ₗ[ℝ] ℝ³) = lamC K • ((1 + K : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) := by
    ext x; simp [Lm]
  rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have h2 : (lamC K) ^ 3 = (detC (1 + K))⁻¹ := by
    unfold lamC
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
    norm_num [Real.rpow_neg_one]
  rw [h2]
  have : LinearMap.det ((1 + K : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) = detC (1 + K) := rfl
  rw [this]
  field_simp

private theorem hasDerivAt_lamC_line (K : ℝ³ →L[ℝ] ℝ³) :
    ∃ l', HasDerivAt (fun s : ℝ => lamC (s • K)) l' 0 := by
  have hd : DifferentiableAt ℝ lamC 0 := contDiffAt_lamC.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => s • K) ((1 : ℝ) • K) 0 := (hasDerivAt_id (0:ℝ)).smul_const K
  have h2 : HasFDerivAt lamC (fderiv ℝ lamC 0) ((0:ℝ) • K) := by
    have h0K : (0:ℝ) • K = 0 := by ext x; simp
    rw [h0K]; exact hd.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  exact ⟨_, h3⟩

private theorem hasDerivAt_tie_line (d u : ℝ³) (h0 : ⟪d, u⟫ = 0) (K : ℝ³ →L[ℝ] ℝ³) :
    HasDerivAt (fun s : ℝ => ⟪Lm (s • K) d, Lm (s • K) u⟫) (⟪K d, u⟫ + ⟪d, K u⟫) 0 := by
  obtain ⟨l', hl⟩ := hasDerivAt_lamC_line K
  have hl2 : HasDerivAt (fun s : ℝ => lamC (s • K) * lamC (s • K)) _ 0 := hl.mul hl
  have hP : HasDerivAt (fun s : ℝ => ⟪d, u⟫ + s * (⟪K d, u⟫ + ⟪d, K u⟫) + s ^ 2 * ⟪K d, K u⟫)
      (⟪K d, u⟫ + ⟪d, K u⟫) 0 := by
    have a1 : HasDerivAt (fun s : ℝ => s * (⟪K d, u⟫ + ⟪d, K u⟫)) (⟪K d, u⟫ + ⟪d, K u⟫) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (⟪K d, u⟫ + ⟪d, K u⟫)
    have a2 : HasDerivAt (fun s : ℝ => s ^ 2 * ⟪K d, K u⟫) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0:ℝ))).mul_const ⟪K d, K u⟫
    have := ((hasDerivAt_const (0:ℝ) ⟪d, u⟫).add a1).add a2
    convert this using 1
    simp
  have hm := hl2.mul hP
  have hfun : (fun s : ℝ => ⟪Lm (s • K) d, Lm (s • K) u⟫) =
      fun s : ℝ => (lamC (s • K) * lamC (s • K)) *
        (⟪d, u⟫ + s * (⟪K d, u⟫ + ⟪d, K u⟫) + s ^ 2 * ⟪K d, K u⟫) := by
    funext s
    simp only [Lm, smul_apply, add_apply,
      one_apply_eq_self, smul_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, RCLike.conj_to_real]
    ring
  rw [hfun]
  convert hm using 1
  have h0K : (0:ℝ) • K = 0 := by ext x; simp
  simp [h0K, lamC_zero, h0]

set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_L_prescribed_ties_core {q : ℕ} (d u : Fin q → ℝ³) (h0 : ∀ t, ⟪d t, u t⟫ = 0)
    (hind : TieIndep d u) :
    ∀ ν > 0, ∃ η > 0, ∀ (d' u' : Fin q → ℝ³) (c : Fin q → ℝ),
      (∀ t, ‖d' t - d t‖ < η ∧ ‖u' t - u t‖ < η ∧ |c t| < η) →
      ∃ L : ℝ³ →L[ℝ] ℝ³, ‖L - 1‖ < ν ∧ LinearMap.det (L : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
        ∀ t, ⟪L (d' t), L (u' t)⟫ = c t := by
  intro ν hν
  let X := (ℝ³ →L[ℝ] ℝ³) × ((Fin q → ℝ³) × (Fin q → ℝ³))
  let x0 : X := (0, (d, u))
  let tieF : X → (Fin q → ℝ) := fun x t => ⟪Lm x.1 (x.2.1 t), Lm x.1 (x.2.2 t)⟫
  have hLm : ContDiffAt ℝ 1 (fun x : X => Lm x.1) x0 :=
    contDiffAt_Lm.comp x0 (contDiff_fst.contDiffAt)
  have hCD : ContDiffAt ℝ 1 tieF x0 := by
    refine contDiffAt_pi.2 fun t => ?_
    have e1 : ContDiff ℝ 1 (fun x : X => x.2.1 t) :=
      by fun_prop
    have e2 : ContDiff ℝ 1 (fun x : X => x.2.2 t) :=
      by fun_prop
    exact (hLm.clm_apply e1.contDiffAt).inner ℝ (hLm.clm_apply e2.contDiffAt)
  set D1 : X →L[ℝ] (Fin q → ℝ) := fderiv ℝ tieF x0 with hD1def
  have hD1 : HasStrictFDerivAt tieF D1 x0 := hCD.hasStrictFDerivAt_fderiv one_ne_zero
  let Fm : X → (Fin q → ℝ) × ((Fin q → ℝ³) × (Fin q → ℝ³)) := fun x => (tieF x, x.2)
  let D' : X →L[ℝ] (Fin q → ℝ) × ((Fin q → ℝ³) × (Fin q → ℝ³)) :=
    D1.prod (ContinuousLinearMap.snd ℝ (ℝ³ →L[ℝ] ℝ³) ((Fin q → ℝ³) × (Fin q → ℝ³)))
  have hF : HasStrictFDerivAt Fm D' x0 :=
    hD1.prodMk (ContinuousLinearMap.snd ℝ (ℝ³ →L[ℝ] ℝ³)
      ((Fin q → ℝ³) × (Fin q → ℝ³))).hasStrictFDerivAt
  -- derivative along K
  have hline : ∀ (K : ℝ³ →L[ℝ] ℝ³) t, D1 (K, 0) t = ⟪K (d t), u t⟫ + ⟪d t, K (u t)⟫ := by
    intro K t
    have hγ : HasDerivAt (fun s : ℝ => ((s • K, (d, u)) : X)) ((K, 0) : X) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const K).prodMk (hasDerivAt_const (0:ℝ) (d, u))
      simpa using this
    have h1 : HasFDerivAt tieF D1 (((0:ℝ) • K, (d, u)) : X) := by
      have h0K : (0:ℝ) • K = 0 := by ext x; simp
      rw [h0K]; exact hD1.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0:ℝ) hγ
    have h3 := (hasDerivAt_pi.1 h2) t
    exact h3.unique (hasDerivAt_tie_line (d t) (u t) (h0 t) K)
  have hsurj : D'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨w, a, b⟩
    obtain ⟨K, hK⟩ := tieΦ_surjective d u hind (w - D1 (0, (a, b)))
    have hKK : D1 (K, 0) = w - D1 (0, (a, b)) := by
      funext t
      rw [hline K t]
      have := congrFun hK t
      simp only [tieΦ, LinearMap.coe_mk, AddHom.coe_mk] at this
      have e := real_inner_comm (K (d t)) (u t)
      linarith [this]
    have hsplit : ((K, (a, b)) : X) = (K, 0) + (0, (a, b)) := by simp
    refine ⟨(K, (a, b)), Prod.ext ?_ rfl⟩
    show D1 (K, (a, b)) = w
    rw [hsplit, map_add, hKK]; abel
  have : CompleteSpace X := by unfold X; infer_instance
  have hmap := hF.map_nhds_eq_of_surj hsurj
  -- the neighbourhood N of x0
  have hdet0 : ContinuousAt (fun x : X => detC (1 + x.1)) x0 :=
    (contDiff_detC.continuous.comp (continuous_const.add continuous_fst)).continuousAt
  have hLc : ContinuousAt (fun x : X => Lm x.1) x0 := hLm.continuousAt
  have hN : {x : X | ‖Lm x.1 - 1‖ < ν ∧ 0 < detC (1 + x.1)} ∈ 𝓝 x0 := by
    refine Filter.Eventually.and ?_ ?_
    · have : ∀ᶠ x in 𝓝 x0, dist (Lm x.1) 1 < ν := by
        have h := hLc.tendsto
        have h0' : Lm x0.1 = 1 := Lm_zero
        rw [h0'] at h
        exact h.eventually (Metric.ball_mem_nhds _ hν)
      exact this.mono (fun x hx => by rw [dist_eq_norm] at hx; exact hx)
    · have : detC (1 + x0.1) = 1 := by simp [x0, detC_one]
      exact hdet0.eventually (lt_mem_nhds (by show (0:ℝ) < detC (1 + x0.1); rw [this]; norm_num))
  have himg := (Filter.image_mem_map hN : Fm '' _ ∈ Filter.map Fm (𝓝 x0))
  rw [hmap] at himg
  have hFx0 : Fm x0 = (0, (d, u)) := by
    simp only [Fm, tieF, x0, Lm_zero]
    ext t <;> simp [h0 t]
  rw [hFx0] at himg
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨η, hη, ?_⟩
  intro d' u' c hc
  have hmem : ((c, (d', u')) : (Fin q → ℝ) × ((Fin q → ℝ³) × (Fin q → ℝ³))) ∈ Metric.ball (0, (d, u)) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hη]; intro t; simpa [Real.dist_eq] using (hc t).2.2
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_pi_lt_iff hη]; intro t; simpa [dist_eq_norm] using (hc t).1
      · rw [dist_pi_lt_iff hη]; intro t; simpa [dist_eq_norm] using (hc t).2.1
  obtain ⟨x, ⟨hx1, hx2⟩, hxF⟩ := hball hmem
  have hx3 : x.2 = (d', u') := congrArg Prod.snd hxF
  have hx4 : tieF x = c := congrArg Prod.fst hxF
  refine ⟨Lm x.1, by simpa using hx1, det_Lm hx2, fun t => ?_⟩
  have := congrFun hx4 t
  simp only [tieF, hx3] at this
  exact this

/-- **Core (open mapping for tie values).**  If `⟪d_t, u_t⟫ = 0` and the tie functionals are
independent, then for every `ν > 0` there is `η > 0` such that for all `(d', u')` within `η` of `(d, u)`
and all target values `c` with `|c_t| < η`, some unimodular `L` with `‖L - 1‖ < ν` has
`⟪L d'_t, L u'_t⟫ = c_t` for all t.  (Proof: open mapping theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`) for the map
`(K, d', u') ↦ (tie values, d', u')` with `L(K) = det(1+K)^(-1/3) • (1+K)`; the derivative in `K` is `K ↦ (f_t(K))_t`, surjective by `TieIndep`.  Original sketch: implicit function theorem for the map
`(s, d', u') ↦ (⟪L(s) d'_t, L(s) u'_t⟫)_t`, `L(s)` a product of shears `y ↦ y + s_i ⟪e_i, y⟫ b_i`,
`e_i ⊥ b_i`, which span `sl₃`; the derivative at `s = 0` pairs `(e b^T)` with the traceless
symmetric tie matrices, and tracelessness is automatic from `⟪d_t, u_t⟫ = 0`.) -/
theorem exists_L_prescribed_ties {q : ℕ} (d u : Fin q → ℝ³) (h0 : ∀ t, ⟪d t, u t⟫ = 0)
    (hind : TieIndep d u) :
    ∀ ν > 0, ∃ η > 0, ∀ (d' u' : Fin q → ℝ³) (c : Fin q → ℝ),
      (∀ t, ‖d' t - d t‖ < η ∧ ‖u' t - u t‖ < η ∧ |c t| < η) →
      ∃ L : ℝ³ →L[ℝ] ℝ³, ‖L - 1‖ < ν ∧ LinearMap.det (L : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
        ∀ t, ⟪L (d' t), L (u' t)⟫ = c t := by
  exact exists_L_prescribed_ties_core d u h0 hind

/-! ### The assembled limit theorem -/

end Minimality
