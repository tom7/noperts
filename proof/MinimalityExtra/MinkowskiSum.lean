module

public import MinimalityExtra
public import Minimality.FirstOrder

/-!
# Minkowski sums of solids that fit at the same rotations

Passages at the same two rotations add up, also when the offsets differ: If the moved shadow of `K` lies in
the interior of the outer shadow of `K`, and the moved shadow of `L` lies in the outer shadow of `L`, then the
moved shadow of `K + L` lies in the interior of the outer shadow of `K + L`, because an open set plus a point
is open. Only one of the two summands has to fit strictly.

The first-order form is `FirstOrderInward.add`. A motion consists of a rotation speed `ω` and a shift
speed. If `V` moves strictly inward and `W` moves weakly inward at the same view with the same `ω`, then the
sum moves strictly inward, with the sum of the two shift speeds. The reason: A side of the shadow of the sum
touches the sum in sums of points at which the parallel sides touch the summands. So one view and one `ω`
serve all solids `a V + b W` with `a > 0` and `b ≥ 0`, whatever the two sizes are.
-/

@[expose] public section

namespace MinimalityExtra

open scoped Pointwise RealInnerProductSpace
open Set Minimality

/-- Passages at the same two linear maps add up; the second one may have contact. -/
theorem passage_smul_add_smul {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (f g : E →ₗ[ℝ] F) {o o' : F}
    {K L : Set E} (hK : ∀ p ∈ K, o + f p ∈ interior (g '' K)) (hL : ∀ p ∈ L, o' + f p ∈ g '' L)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∀ x ∈ a • K + b • L, (a • o + b • o') + f x ∈ interior (g '' (a • K + b • L)) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨q', hq', hqq⟩ := hL q hq
  have hsub : a • interior (g '' K) + {b • g q'} ⊆ g '' (a • K + b • L) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, _, rfl, rfl⟩
    obtain ⟨p', hp', rfl⟩ := interior_subset hy
    exact ⟨a • p' + b • q', add_mem_add (smul_mem_smul_set hp') (smul_mem_smul_set hq'), by simp⟩
  refine interior_maximal hsub (isOpen_interior.smul₀ ha).add_right
    ⟨_, smul_mem_smul_set (hK p hp), _, rfl, ?_⟩
  simp only [hqq, map_add, map_smul, smul_add]
  abel

theorem _root_.MinimalityExtra.minkowskiSumIsRupert : MinkowskiSumIsRupert := by
  intro V W D a b ha hD Fits
  have key : ∀ R O o o', Fits R O o o' →
      {(a • o + b • o') + proj_xy (R.toEuclideanLin p) | p ∈ convexHull ℝ (D : Set ℝ³)} ⊆
        interior {proj_xy (O.toEuclideanLin p) | p ∈ convexHull ℝ (D : Set ℝ³)} := by
    rintro R O o o' ⟨h, h'⟩
    rw [hD]
    rintro _ ⟨x, hx, rfl⟩
    exact passage_smul_add_smul (projL ∘ₗ R.toEuclideanLin) (projL ∘ₗ O.toEuclideanLin)
      (fun p hp => h ⟨p, hp, rfl⟩) (fun p hp => h' ⟨p, hp, rfl⟩) ha b x hx
  refine ⟨fun ⟨R, hR, O, hO, o, o', h⟩ => ⟨R, hR, _, O, hO, key R O o o' h⟩, fun H ε hε => ?_⟩
  have h1 : 0 < 1 + |a| + |b| := by positivity
  obtain ⟨R, hR, O, hO, o, o', hRO, ho, ho', h⟩ := H (ε / (1 + |a| + |b|)) (by positivity)
  have hle : ε / (1 + |a| + |b|) ≤ ε :=
    div_le_self hε.le (by linarith [abs_nonneg a, abs_nonneg b])
  refine ⟨R, hR, _, O, hO, fun i j => (hRO i j).trans_le hle, ?_, key R O o o' h⟩
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a| * ‖o‖ + |b| * ‖o'‖
      ≤ |a| * (ε / (1 + |a| + |b|)) + |b| * (ε / (1 + |a| + |b|)) := by gcongr
    _ < (1 + |a| + |b|) * (ε / (1 + |a| + |b|)) := by
        have : 0 < ε / (1 + |a| + |b|) := by positivity
        linarith
    _ = ε := by field_simp

/-! ### First-order motions -/

/-- The first-order motion `(ω, τ)` moves no point of `V` across a supporting line of the shadow of `V`. Unlike in
`FirstOrderInward`, a point on the outline may move along it or stand still. -/
def FirstOrderWeaklyInward (V : Finset ℝ³) (ω τ : ℝ³) : Prop :=
  ∀ v ∈ V, ∀ n : ℝ², (∀ q ∈ V, ⟪n, proj_xy q⟫ ≤ ⟪n, proj_xy v⟫) → ⟪n, screenVel ω τ v⟫ ≤ 0

/-- If a linear function `ψ` is at most `M` on `V`, and an affine function `φ` is negative at the points of `V`
where `ψ` is `M`, then the same is true on the hull of `V`. -/
theorem affine_neg_of_maximal {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E} (ψ : E →ₗ[ℝ] ℝ)
    (φ : E →ᵃ[ℝ] ℝ) {M : ℝ} (hM : ∀ v ∈ V, ψ v ≤ M) (h : ∀ v ∈ V, ψ v = M → φ v < 0) {x : E}
    (hx : x ∈ convexHull ℝ V) (hxM : ψ x = M) : φ x < 0 := by
  have hc : Convex ℝ {y : E | ψ y ≤ M ∧ (ψ y = M → φ y < 0)} := by
    refine convex_iff_forall_pos.2 fun y hy z hz s t hs ht hst => ?_
    have h1 : ψ (s • y + t • z) = s * ψ y + t * ψ z := by simp
    have h2 : φ (s • y + t • z) = s * φ y + t * φ z := by
      simpa using Convex.combo_affine_apply (f := φ) hst
    have h3 : M = s * M + t * M := by rw [← add_mul, hst, one_mul]
    have hy' := mul_le_mul_of_nonneg_left hy.1 hs.le
    have hz' := mul_le_mul_of_nonneg_left hz.1 ht.le
    refine ⟨by rw [h1]; linarith, fun he => ?_⟩
    rw [h1] at he
    have ey : ψ y = M := mul_left_cancel₀ hs.ne' (by linarith)
    have ez : ψ z = M := mul_left_cancel₀ ht.ne' (by linarith)
    rw [h2]
    linarith [mul_neg_of_pos_of_neg hs (hy.2 ey), mul_neg_of_pos_of_neg ht (hz.2 ez)]
  have hV : V ⊆ {y : E | ψ y ≤ M ∧ (ψ y = M → φ y < 0)} := fun v hv => ⟨hM v hv, h v hv⟩
  exact (convexHull_min hV hc hx).2 hxM

/-- The same with `φ ≤ 0`. -/
theorem affine_nonpos_of_maximal {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E} (ψ : E →ₗ[ℝ] ℝ)
    (φ : E →ᵃ[ℝ] ℝ) {M : ℝ} (hM : ∀ v ∈ V, ψ v ≤ M) (h : ∀ v ∈ V, ψ v = M → φ v ≤ 0) {x : E}
    (hx : x ∈ convexHull ℝ V) (hxM : ψ x = M) : φ x ≤ 0 := by
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have := affine_neg_of_maximal ψ (φ - AffineMap.const ℝ E δ) hM
    (fun v hv he => by simpa using (h v hv he).trans_lt hδ) hx hxM
  simpa using this

/-- The speed of a point in the direction `n`, as an affine function of the point. -/
noncomputable def speed (ω τ : ℝ³) (n : ℝ²) : ℝ³ →ᵃ[ℝ] ℝ :=
  ((innerₛₗ ℝ n) ∘ₗ projL ∘ₗ (crossMatrix ω).toEuclideanLin).toAffineMap +
    AffineMap.const ℝ ℝ³ ⟪n, projL τ⟫

theorem speed_apply (ω τ : ℝ³) (n : ℝ²) (x : ℝ³) : speed ω τ n x = ⟪n, screenVel ω τ x⟫ := by
  change ⟪n, projL _⟫ + ⟪n, projL τ⟫ = ⟪n, projL _⟫
  rw [map_add, inner_add_right]

theorem screenVel_add_add (ω τ τ' x y : ℝ³) :
    screenVel ω (τ + τ') (x + y) = screenVel ω τ x + screenVel ω τ' y := by
  change projL _ = projL _ + projL _
  simp only [map_add]
  abel

/-- **First-order motions with the same rotation speed add up.** At the standard view, let `V` move strictly
inward with `(ω, τ)` and `W` weakly inward with `(ω, τ')`. Then every solid with the hull `hull V + hull W` moves
strictly inward with `(ω, τ + τ')`. -/
theorem FirstOrderInward.add {V W D : Finset ℝ³} {ω τ τ' : ℝ³}
    (hD : convexHull ℝ (D : Set ℝ³) = convexHull ℝ (V : Set ℝ³) + convexHull ℝ (W : Set ℝ³))
    (hV : FirstOrderInward V ω τ) (hW : FirstOrderWeaklyInward W ω τ') :
    FirstOrderInward D ω (τ + τ') := by
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := hD ▸ subset_convexHull ℝ (D : Set ℝ³) hd
  have hS : ∀ K : Set ℝ³, proj_xy '' K = projL '' K := fun _ => rfl
  have hadd : proj_xy '' convexHull ℝ (D : Set ℝ³) =
      projL '' convexHull ℝ (V : Set ℝ³) + projL '' convexHull ℝ (W : Set ℝ³) := by
    rw [hD, hS, image_add]
  have hmem : proj_xy (x + y) ∈ proj_xy '' convexHull ℝ (D : Set ℝ³) :=
    mem_image_of_mem _ (subset_convexHull ℝ _ hd)
  refine isInwardAt_of_forall_normal ?_ ?_ (subset_closure hmem) _ ?_
  · rw [hS]
    exact (convex_convexHull ℝ _).linear_image projL
  · obtain ⟨v, hv⟩ : (V : Set ℝ³).Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
    obtain ⟨s, -, hs⟩ := hV v hv
    rw [hadd]
    have hy' : {projL y} ⊆ projL '' convexHull ℝ (W : Set ℝ³) :=
      singleton_subset_iff.2 (mem_image_of_mem _ hy)
    exact ⟨_, interior_maximal (add_subset_add interior_subset hy')
      isOpen_interior.add_right (add_mem_add hs rfl)⟩
  · intro n hn hmax
    have hmax' : ∀ p ∈ convexHull ℝ (V : Set ℝ³), ∀ q ∈ convexHull ℝ (W : Set ℝ³),
        ⟪n, projL p⟫ + ⟪n, projL q⟫ ≤ ⟪n, projL x⟫ + ⟪n, projL y⟫ := by
      intro p hp q hq
      have := hmax _ ⟨p + q, hD ▸ add_mem_add hp hq, rfl⟩
      change ⟪n, projL (p + q) - projL (x + y)⟫ ≤ 0 at this
      rw [inner_sub_right, map_add, map_add, inner_add_right, inner_add_right] at this
      linarith
    have hx' : ∀ p ∈ convexHull ℝ (V : Set ℝ³), ⟪n, projL p⟫ ≤ ⟪n, projL x⟫ := fun p hp => by
      linarith [hmax' p hp y hy]
    have hy' : ∀ q ∈ convexHull ℝ (W : Set ℝ³), ⟪n, projL q⟫ ≤ ⟪n, projL y⟫ := fun q hq => by
      linarith [hmax' x hx q hq]
    have h1 : speed ω τ n x < 0 := by
      refine affine_neg_of_maximal ((innerₛₗ ℝ n) ∘ₗ projL) _
        (fun v hv => hx' v (subset_convexHull ℝ _ hv)) (fun v hv he => ?_) hx rfl
      rw [speed_apply]
      refine (hV v hv).inner_neg hn ?_
      rintro _ ⟨p, hp, rfl⟩
      have he' : ⟪n, projL v⟫ = ⟪n, projL x⟫ := he
      change ⟪n, projL p - projL v⟫ ≤ 0
      rw [inner_sub_right]
      linarith [hx' p hp]
    have h2 : speed ω τ' n y ≤ 0 := by
      refine affine_nonpos_of_maximal ((innerₛₗ ℝ n) ∘ₗ projL) _
        (fun v hv => hy' v (subset_convexHull ℝ _ hv)) (fun v hv he => ?_) hy rfl
      rw [speed_apply]
      refine hW v hv n fun q hq => ?_
      have he' : ⟪n, projL v⟫ = ⟪n, projL y⟫ := he
      change ⟪n, projL q⟫ ≤ ⟪n, projL v⟫
      linarith [hy' q (subset_convexHull ℝ _ hq)]
    rw [speed_apply] at h1 h2
    rw [screenVel_add_add, inner_add_right]
    linarith

/-- The same at the view of any rotation `Q`: The sum has an inward motion, so it is locally Rupert. -/
theorem hasInwardMotion_add {V W D : Finset ℝ³} {ω τ τ' : ℝ³} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ SO3)
    (hD : convexHull ℝ (D : Set ℝ³) = convexHull ℝ (V : Set ℝ³) + convexHull ℝ (W : Set ℝ³))
    (hV : FirstOrderInward (V.image Q.toEuclideanLin) ω τ)
    (hW : FirstOrderWeaklyInward (W.image Q.toEuclideanLin) ω τ') : HasInwardMotion D := by
  refine ⟨Q, hQ, ω, τ + τ', FirstOrderInward.add ?_ hV hW⟩
  simp only [Finset.coe_image, ← LinearMap.image_convexHull, hD, image_add]

end MinimalityExtra

end
