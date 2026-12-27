module

public import MinimalityExtra
public import Minimality.BoxLemma
public import MinimalityExtra.CloseVertices
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A plane section that holds an enlarged shadow

Proofs of `SectionHoldsShadowIsRupert`, `AffineSelfMapIsRupert`, `SolidNearBoxIsRupert`, `SolidNearCubeIsRupert` and
`InwardAffineFieldIsLocallyRupert`.

- `isRupert_of_screens`: Rupert, with two screens given by their axes instead of rotations.
- `isRupert_of_enlarged`: Points of the solid whose shadow is an enlarged shadow of the solid.
- `exists_circular_section`: A symmetric linear map of the space has a plane on which it acts, up to vectors perpendicular to
  the plane, as the middle eigenvalue.
- `isRupert_of_rectangles`: One shadow in a rectangle, and another one that reaches beyond the corners of a larger rectangle.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

open Minimality

namespace SectionShadow

/-! ### Two screens -/

/-- The projection to the screen with the axes `e 0`, `e 1`. -/
noncomputable def screen (e : Fin 2 → ℝ³) : ℝ³ →ₗ[ℝ] ℝ² where
  toFun x := !₂[⟪e 0, x⟫, ⟪e 1, x⟫]
  map_add' x y := by ext i; fin_cases i <;> simp [inner_add_right]
  map_smul' c x := by ext i; fin_cases i <;> simp [inner_smul_right]

theorem screen_apply (e : Fin 2 → ℝ³) (x : ℝ³) (i : Fin 2) : screen e x i = ⟪e i, x⟫ := by
  fin_cases i <;> rfl

theorem inner_self_one {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (i : Fin 2) : ⟪e i, e i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he.1 i, one_pow]

theorem inner_01 {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) : ⟪e 0, e 1⟫ = 0 := he.2 (by decide)

theorem inner_10 {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) : ⟪e 1, e 0⟫ = 0 := he.2 (by decide)

/-- A screen is what a rotation shows on the standard screen. -/
theorem exists_rotation {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x, proj_xy (R.toEuclideanLin x) = screen e x := by
  refine ⟨frameMat (e 0) (e 1), frameMat_mem_SO3 _ _ (inner_self_one he 0) (inner_self_one he 1) (inner_01 he),
    fun x => ?_⟩
  ext i
  rw [screen_apply]
  fin_cases i <;>
    simp [proj_xy, frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.inner_apply] <;> ring

theorem screen_surjective {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) : Function.Surjective (screen e) := by
  intro p
  refine ⟨p 0 • e 0 + p 1 • e 1, ?_⟩
  ext i
  rw [screen_apply, inner_add_right, inner_smul_right, inner_smul_right]
  fin_cases i
  · simp [he.1, inner_01 he]
  · simp [he.1, inner_10 he]

/-- An inner point of the solid is seen in the interior of the shadow. -/
theorem screen_mem_interior {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) {K : Set ℝ³} {y : ℝ³} (hy : y ∈ interior K) :
    screen e y ∈ interior (screen e '' K) :=
  ((screen e).isOpenMap_of_finiteDimensional (screen_surjective he)).image_interior_subset K ⟨y, hy, rfl⟩

/-- Rupert, with two screens given by their axes. -/
theorem isRupert_of_screens {V : Finset ℝ³} {e f : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (t : ℝ²) (h : ∀ x ∈ V, t + screen e x ∈ interior (screen f '' convexHull ℝ (V : Set ℝ³))) : IsRupert V := by
  obtain ⟨R, hR, hRe⟩ := exists_rotation he
  obtain ⟨Q, hQ, hQf⟩ := exists_rotation hf
  rw [isRupert_iff_shadows]
  refine ⟨R, hR, t, Q, hQ, ?_⟩
  have hO : outerShadow Q (convexHull ℝ (V : Set ℝ³)) = screen f '' convexHull ℝ (V : Set ℝ³) := by
    ext p; simp only [outerShadow, hQf]; rfl
  rw [hO]
  have hc : Convex ℝ (screen f '' convexHull ℝ (V : Set ℝ³)) := (convex_convexHull ℝ _).linear_image _
  let g : ℝ³ →ᵃ[ℝ] ℝ² := (screen e).toAffineMap + AffineMap.const ℝ ℝ³ t
  have hg : ∀ x, g x = t + screen e x := fun x => add_comm _ _
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ g ⁻¹' interior (screen f '' convexHull ℝ (V : Set ℝ³)) := by
    refine convexHull_min (fun x hx => ?_) (hc.interior.affine_preimage g)
    rw [Set.mem_preimage, hg]
    exact h x hx
  rintro _ ⟨x, hx, rfl⟩
  have := hsub hx
  rwa [Set.mem_preimage, hg, ← hRe] at this

/-- If points of the solid show an enlarged shadow of the solid, then it is Rupert. -/
theorem isRupert_of_enlarged {V : Finset ℝ³} {e f : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {s : ℝ} (hs : 1 < s) (t : ℝ²)
    (h : ∀ x ∈ V, ∃ y ∈ convexHull ℝ (V : Set ℝ³), screen f y = t + s • screen e x) : IsRupert V := by
  obtain ⟨z, hz⟩ := hV
  have h0 : (0 : ℝ) < s := by linarith
  refine isRupert_of_screens he hf ((1 - s⁻¹) • screen f z + s⁻¹ • t) fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := h x hx
  have hi : (1 - s⁻¹) • z + s⁻¹ • y ∈ interior (convexHull ℝ (V : Set ℝ³)) :=
    (convex_convexHull ℝ _).combo_interior_self_mem_interior hz hy (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs))
      (inv_pos.mpr h0).le (by ring)
  have := screen_mem_interior hf hi
  rwa [map_add, map_smul, map_smul, hxy, smul_add, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, ← add_assoc] at this

end SectionShadow

open SectionShadow in
theorem sectionHoldsShadowIsRupert : SectionHoldsShadowIsRupert := by
  intro V e f q s he hf hV hs h
  refine isRupert_of_enlarged he hf hV hs (screen f q) fun x hx => ?_
  refine ⟨_, h (screen e x) ⟨x, subset_convexHull ℝ _ hx, rfl⟩, ?_⟩
  ext i
  simp only [screen_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right]
  fin_cases i
  · simp [hf.1, inner_01 hf]
  · simp [hf.1, inner_10 hf]

namespace SectionShadow

/-! ### The circular section -/

theorem exists_mix {l0 l1 l2 : ℝ} (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) :
    ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ α ^ 2 * l0 + β ^ 2 * l2 = l1 := by
  rcases (h12.trans h01).eq_or_lt with h | h
  · exact ⟨1, 0, by norm_num, by linarith⟩
  · have hd : 0 < l0 - l2 := sub_pos.mpr h
    refine ⟨√((l1 - l2) / (l0 - l2)), √((l0 - l1) / (l0 - l2)), ?_, ?_⟩ <;>
      rw [Real.sq_sqrt (div_nonneg (by linarith) hd.le), Real.sq_sqrt (div_nonneg (by linarith) hd.le)] <;>
      field_simp <;> ring

/-- A symmetric map has a plane with the axes `f 0`, `f 1` on which its form is `μ ‖w‖²`, where `μ` is the middle eigenvalue. Each plane
contains a vector on which the form is at most `μ ‖w‖²`. -/
theorem exists_circular_section {A : ℝ³ →ₗ[ℝ] ℝ³} (hA : A.IsSymmetric) :
    ∃ (f : Fin 2 → ℝ³) (μ : ℝ), Orthonormal ℝ f ∧ ⟪f 0, A (f 0)⟫ = μ ∧ ⟪f 1, A (f 1)⟫ = μ ∧ ⟪f 0, A (f 1)⟫ = 0 ∧
      ∀ P : Submodule ℝ ℝ³, 2 ≤ Module.finrank ℝ P → ∃ w ∈ P, w ≠ 0 ∧ ⟪w, A w⟫ ≤ μ * ‖w‖ ^ 2 := by
  have hn : Module.finrank ℝ ℝ³ = 3 := by simp
  set b := hA.eigenvectorBasis hn
  set l := hA.eigenvalues hn
  have hl : Antitone l := hA.eigenvalues_antitone hn
  have hb : ∀ i, A (b i) = l i • b i := fun i => hA.apply_eigenvectorBasis hn i
  have h1 : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have h2 : ∀ i j, i ≠ j → ⟪b i, b j⟫ = 0 := fun i j h => b.orthonormal.2 h
  obtain ⟨α, β, h3, h4⟩ := exists_mix (hl (show (0 : Fin 3) ≤ 1 by decide)) (hl (show (1 : Fin 3) ≤ 2 by decide))
  have h02 := h2 0 2 (by decide)
  have h20 := h2 2 0 (by decide)
  have h01 := h2 0 1 (by decide)
  have h21 := h2 2 1 (by decide)
  have f00 : ⟪α • b 0 + β • b 2, α • b 0 + β • b 2⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h02, h20]
    linear_combination h3
  have f01 : ⟪α • b 0 + β • b 2, b 1⟫ = 0 := by
    simp only [inner_add_left, real_inner_smul_left, h01, h21]; ring
  refine ⟨![α • b 0 + β • b 2, b 1], l 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using f00
    · simpa using f01
    · simpa [real_inner_comm] using f01
    · simp
  · simp only [Matrix.cons_val_zero, map_add, map_smul, hb, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h02, h20]
    linear_combination h4
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hb, real_inner_smul_right, h1, mul_one]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hb, real_inner_smul_right, f01, mul_zero]
  · intro P hP
    have hk : LinearMap.ker ((innerₛₗ ℝ (b 0)).comp P.subtype) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega)
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have hw1 : ⟪b 0, (w : ℝ³)⟫ = 0 := by simpa using hw
    refine ⟨w, w.2, by simpa using hw0, ?_⟩
    have e1 : ⟪(w : ℝ³), A w⟫ = ∑ i, l i * ⟪b i, (w : ℝ³)⟫ ^ 2 := by
      rw [← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hA (b i) w, hb, real_inner_smul_left, real_inner_comm]; ring
    have e2 : ‖(w : ℝ³)‖ ^ 2 = ∑ i, ⟪b i, (w : ℝ³)⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm]; ring
    rw [e1, e2, Fin.sum_univ_three, Fin.sum_univ_three, hw1]
    have := mul_le_mul_of_nonneg_right (hl (show (1 : Fin 3) ≤ 2 by decide)) (sq_nonneg ⟪b 2, (w : ℝ³)⟫)
    linarith

/-! ### Affine maps -/

/-- If `L` makes the vectors of a plane longer, then its transpose does so on the image of the plane. -/
theorem adjoint_longer {L : ℝ³ →ₗ[ℝ] ℝ³} {v : ℝ³} (h : ‖v‖ < ‖L v‖) : ‖L v‖ < ‖LinearMap.adjoint L (L v)‖ := by
  have h1 : ‖L v‖ ^ 2 ≤ ‖LinearMap.adjoint L (L v)‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
    exact real_inner_le_norm _ _
  have h2 := norm_nonneg v
  have h3 := norm_nonneg (LinearMap.adjoint L (L v))
  by_contra hc
  nlinarith only [h, h1, h2, hc]

end SectionShadow

open SectionShadow in
theorem affineSelfMapIsRupert : AffineSelfMapIsRupert := by
  intro V T P hV hT hP hlong
  set L := T.linear with hL
  set A : ℝ³ →ₗ[ℝ] ℝ³ := L ∘ₗ LinearMap.adjoint L with hA
  have hAi : ∀ x y, ⟪x, A y⟫ = ⟪LinearMap.adjoint L x, LinearMap.adjoint L y⟫ := fun x y => by
    rw [LinearMap.adjoint_inner_left]; rfl
  have hAs : A.IsSymmetric := fun x y => by rw [hAi, real_inner_comm, hAi, real_inner_comm]
  obtain ⟨f, μ, hf, h0, h1, h01, hμ⟩ := exists_circular_section hAs
  have hμ1 : 1 < μ := by
    have hinj : Function.Injective (L.domRestrict P) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv0
      have := hlong v v.2 (by simpa using hv0)
      rw [show L v = 0 from hv, norm_zero] at this
      exact absurd this (not_lt.mpr (norm_nonneg _))
    obtain ⟨w, hw, hw0, hle⟩ := hμ (LinearMap.range (L.domRestrict P)) (by rwa [LinearMap.finrank_range_of_inj hinj])
    obtain ⟨v, rfl⟩ := hw
    have hv0 : (v : ℝ³) ≠ 0 := by rintro h; exact hw0 (by simp [h])
    have h2 := adjoint_longer (hlong v v.2 hv0)
    change ⟪L v, A (L v)⟫ ≤ μ * ‖L v‖ ^ 2 at hle
    rw [hAi, real_inner_self_eq_norm_sq] at hle
    have h3 := norm_nonneg (L v)
    by_contra hc
    nlinarith only [h2, hle, h3, hc, sq_nonneg ‖L v‖]
  have hs1 : 1 < √μ := by rw [Real.lt_sqrt zero_le_one]; simpa using hμ1
  have hs0 : 0 < √μ := by linarith
  have hsq : √μ * √μ = μ := Real.mul_self_sqrt (by linarith)
  set e : Fin 2 → ℝ³ := fun i => (√μ)⁻¹ • LinearMap.adjoint L (f i) with he
  have hij : ∀ i j, ⟪e i, e j⟫ = μ⁻¹ * ⟪f i, A (f j)⟫ := fun i j => by
    rw [he, real_inner_smul_left, real_inner_smul_right, hAi, ← mul_assoc, ← mul_inv, hsq]
  have hμ0 : μ ≠ 0 := by linarith
  have heo : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hij]
    have h10 : ⟪f 1, A (f 0)⟫ = 0 := by rw [← hAs, real_inner_comm]; exact h01
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h01, h10, hμ0]
  refine isRupert_of_enlarged heo hf hV hs1 (screen f (T 0)) fun x hx => ⟨T x, hT x hx, ?_⟩
  have hx : T x = L x + T 0 := by
    have := T.map_vadd 0 x
    simpa using this
  ext i
  simp only [screen_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hx, inner_add_right, he, real_inner_smul_left, LinearMap.adjoint_inner_left, mul_inv_cancel_left₀ hs0.ne']
  ring

namespace SectionShadow

/-! ### Rectangles -/

/-- A convex compact set in the plane that reaches beyond each corner of a rectangle contains the rectangle. -/
theorem mem_of_corners {S : Set ℝ²} (hS : Convex ℝ S) (hc : IsClosed S) {A B : ℝ} {p : ℝ²}
    (h : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∃ q ∈ S, A ≤ σ * q 0 ∧ B ≤ τ * q 1)
    (h0 : |p 0| ≤ A) (h1 : |p 1| ≤ B) : p ∈ S := by
  by_contra hp
  obtain ⟨g, u, hg, hu⟩ := geometric_hahn_banach_closed_point hS hc hp
  have hgx : ∀ q : ℝ², g q = q 0 * g (EuclideanSpace.single 0 1) + q 1 * g (EuclideanSpace.single 1 1) := by
    intro q
    have : q = q 0 • EuclideanSpace.single 0 1 + q 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp
  set α := g (EuclideanSpace.single 0 1)
  set β := g (EuclideanSpace.single 1 1)
  have key : ∀ γ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x y C : ℝ, |x| ≤ C → C ≤ σ * y → x * γ ≤ y * γ := by
    intro γ
    rcases le_total 0 γ with hγ | hγ
    · exact ⟨1, Or.inl rfl, fun x y C h1 h2 => mul_le_mul_of_nonneg_right (by linarith [le_abs_self x]) hγ⟩
    · exact ⟨-1, Or.inr rfl, fun x y C h1 h2 => mul_le_mul_of_nonpos_right (by linarith [neg_abs_le x]) hγ⟩
  obtain ⟨σ, hσ, kσ⟩ := key α
  obtain ⟨τ, hτ, kτ⟩ := key β
  obtain ⟨q, hq, q0, q1⟩ := h σ τ hσ hτ
  have h2 := hg q hq
  rw [hgx] at h2 hu
  linarith [kσ _ _ _ h0 q0, kτ _ _ _ h1 q1]

/-- One shadow is in a rectangle with the half sides `a`, `b`. Another one reaches beyond each corner of a rectangle with larger half sides. -/
theorem isRupert_of_rectangles {V : Finset ℝ³} {e f : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (m : ℝ³) {a b A B : ℝ} (hA : a < A) (hB : b < B) (hin : ∀ x ∈ V, |⟪e 0, x - m⟫| ≤ a ∧ |⟪e 1, x - m⟫| ≤ b)
    (hout : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∃ y ∈ convexHull ℝ (V : Set ℝ³),
      A ≤ σ * ⟪f 0, y - m⟫ ∧ B ≤ τ * ⟪f 1, y - m⟫) : IsRupert V := by
  refine isRupert_of_screens he hf (screen f m - screen e m) fun x hx => ?_
  have hK : IsCompact (convexHull ℝ (V : Set ℝ³)) := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcl : IsClosed (screen f '' convexHull ℝ (V : Set ℝ³)) :=
    (hK.image (screen f).continuous_of_finiteDimensional).isClosed
  have hcv : Convex ℝ (screen f '' convexHull ℝ (V : Set ℝ³)) := (convex_convexHull ℝ _).linear_image _
  let U : Set ℝ² := {p | |p 0 - ⟪f 0, m⟫| < A ∧ |p 1 - ⟪f 1, m⟫| < B}
  have hU : IsOpen U := by
    have c0 : Continuous fun p : ℝ² => |p 0 - ⟪f 0, m⟫| := by fun_prop
    have c1 : Continuous fun p : ℝ² => |p 1 - ⟪f 1, m⟫| := by fun_prop
    exact (isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const)
  refine interior_maximal (s := screen f '' convexHull ℝ (V : Set ℝ³)) (t := U) ?_ hU ?_
  · rintro p ⟨p0, p1⟩
    let S : Set ℝ² := (fun q => q + screen f m) ⁻¹' (screen f '' convexHull ℝ (V : Set ℝ³))
    have hSc : Convex ℝ S := hcv.translate_preimage_left (screen f m)
    have hScl : IsClosed S := hcl.preimage (by fun_prop)
    have := mem_of_corners (S := S) (A := A) (B := B) (p := p - screen f m) hSc hScl ?_ ?_ ?_
    · simpa [S] using this
    · intro σ τ hσ hτ
      obtain ⟨y, hy, y0, y1⟩ := hout σ τ hσ hτ
      refine ⟨screen f (y - m), ⟨y, hy, by simp⟩, ?_, ?_⟩ <;> rwa [screen_apply]
    · rw [PiLp.sub_apply, screen_apply]; exact p0.le
    · rw [PiLp.sub_apply, screen_apply]; exact p1.le
  · obtain ⟨h0, h1⟩ := hin x hx
    rw [inner_sub_right] at h0 h1
    constructor
    · simp only [PiLp.add_apply, PiLp.sub_apply, screen_apply]
      rw [show ⟪f 0, m⟫ - ⟪e 0, m⟫ + ⟪e 0, x⟫ - ⟪f 0, m⟫ = ⟪e 0, x⟫ - ⟪e 0, m⟫ by ring]; linarith
    · simp only [PiLp.add_apply, PiLp.sub_apply, screen_apply]
      rw [show ⟪f 1, m⟫ - ⟪e 1, m⟫ + ⟪e 1, x⟫ - ⟪f 1, m⟫ = ⟪e 1, x⟫ - ⟪e 1, m⟫ by ring]; linarith

/-- A point near `m + p` has nearly the same coordinates as `p`. -/
theorem near_coord {y m p g : ℝ³} {r σ : ℝ} (hg : ‖g‖ = 1) (hσ : σ = 1 ∨ σ = -1) (h : dist y (m + p) ≤ r) :
    σ * ⟪g, p⟫ - r ≤ σ * ⟪g, y - m⟫ := by
  have h1 : |⟪g, y - (m + p)⟫| ≤ r := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hg, one_mul, ← dist_eq_norm]
  have h2 : ⟪g, y - m⟫ = ⟪g, p⟫ + ⟪g, y - (m + p)⟫ := by rw [← inner_add_right]; congr 1; abel
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  rw [h2]
  rcases hσ with rfl | rfl <;> linarith

/-- Inner products in the coordinates of an orthonormal basis. -/
theorem inner_in_basis (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (x y z x' y' z' : ℝ) :
    ⟪x • u 0 + y • u 1 + z • u 2, x' • u 0 + y' • u 1 + z' • u 2⟫ = x * x' + y * y' + z * z' := by
  have h : ∀ i j, ⟪u i, u j⟫ = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.mp u.orthonormal
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h]
  simp
  ring

/-- Two vectors given in the coordinates of an orthonormal basis are the axes of a screen. -/
theorem orthonormal_coord (u : OrthonormalBasis (Fin 3) ℝ ℝ³) {x y z x' y' z' : ℝ} (h1 : x * x + y * y + z * z = 1)
    (h2 : x' * x' + y' * y' + z' * z' = 1) (h3 : x * x' + y * y' + z * z' = 0) :
    Orthonormal ℝ ![x • u 0 + y • u 1 + z • u 2, x' • u 0 + y' • u 1 + z' • u 2] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact (inner_in_basis u ..).trans h1
  · exact (inner_in_basis u ..).trans h3
  · exact (inner_in_basis u ..).trans (by change _ = (0 : ℝ); linarith)
  · exact (inner_in_basis u ..).trans h2

theorem orthonormal_two (u : OrthonormalBasis (Fin 3) ℝ ℝ³) : Orthonormal ℝ ![u 0, u 1] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

end SectionShadow

open SectionShadow in
theorem solidNearBoxIsRupert : SolidNearBoxIsRupert := by
  intro V u m a b c r hc hd hin hout
  set d := √(a ^ 2 + b ^ 2)
  have hdd : d * d = a ^ 2 + b ^ 2 := Real.mul_self_sqrt (by positivity)
  have hr : 0 ≤ r := by
    obtain ⟨x, -, hx⟩ := hout 1 1 (Or.inl rfl) (Or.inl rfl)
    exact dist_nonneg.trans hx
  have hd0 : 0 < d := by
    rcases (Real.sqrt_nonneg (a ^ 2 + b ^ 2)).eq_or_lt with h | h
    · have : a = 0 := by
        have h' : d = 0 := h.symm
        rw [h'] at hdd; nlinarith only [hd, hdd, hr, h, sq_nonneg b]
      change 0 = d at h
      linarith
    · exact h
  have hf := orthonormal_coord u (x := a / d) (y := b / d) (z := 0) (x' := 0) (y' := 0) (z' := 1)
    (by field_simp; linarith) (by norm_num) (by norm_num)
  refine isRupert_of_rectangles (orthonormal_two u) hf m (a := a / 2 + r) (b := b / 2 + r) (A := d / 2 - r)
    (B := c / 2 - r) (by linarith) (by linarith) (fun x hx => by simpa using hin x hx) fun σ τ hσ hτ => ?_
  obtain ⟨y, hy, hyd⟩ := hout σ τ hσ hτ
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  refine ⟨y, hy, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (near_coord (hf.1 0) hσ hyd)
    rw [Matrix.cons_val_zero, inner_in_basis]
    field_simp
    linear_combination hdd - (a ^ 2 + b ^ 2) * hσ2
  · refine le_trans (le_of_eq ?_) (near_coord (hf.1 1) hτ hyd)
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, inner_in_basis]
    linear_combination -(c / 2) * hτ2

namespace SectionShadow

/-- If a convex set has points near `p` and `q`, then also near the points between them. -/
theorem near_combo {K : Set ℝ³} (hK : Convex ℝ K) {r : ℝ} {p q : ℝ³} (hp : ∃ x ∈ K, dist x p ≤ r)
    (hq : ∃ x ∈ K, dist x q ≤ r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {z : ℝ³} (hz : z = s • p + t • q) : ∃ x ∈ K, dist x z ≤ r := by
  subst hz
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨y, hy, hyq⟩ := hq
  refine ⟨s • x + t • y, hK hx hy hs ht hst, ?_⟩
  have h1 := dist_add_add_le (s • x) (t • y) (s • p) (t • q)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at h1
  have h2 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left hxp hs, mul_le_mul_of_nonneg_left hyq ht]

end SectionShadow

open SectionShadow in
theorem solidNearCubeIsRupert : SolidNearCubeIsRupert := by
  intro V u m r hr hin hout
  have hK := convex_convexHull ℝ (V : Set ℝ³)
  set w := √2
  have hw : w * w = 2 := Real.mul_self_sqrt (by norm_num)
  have hw0 : 0 < w := by positivity
  have hw1 : 1.4142 < w := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf := orthonormal_coord u (x := w / 2) (y := -(w / 2)) (z := 0) (x' := w / 6) (y' := w / 6) (z' := 2 * w / 3)
    (by linear_combination hw / 2) (by linear_combination hw / 2) (by ring)
  refine isRupert_of_rectangles (orthonormal_two u) hf m (a := 1 / 2 + r) (b := 1 / 2 + r) (A := 3 * w / 8 - r)
    (B := 3 * w / 8 - r) (by linarith) (by linarith) (fun x hx => by simpa using hin x hx) fun σ τ hσ hτ => ?_
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  -- the corner of the square, between two corners of the cube
  have hy : ∃ y ∈ convexHull ℝ (V : Set ℝ³), dist y (m + (((3 * σ + τ) / 8) • u 0 + ((τ - 3 * σ) / 8) • u 1 +
      (τ / 2) • u 2)) ≤ r := by
    have n := fun (i j k : ℝ) (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1) =>
      hout ![i, j, k] (by intro l; fin_cases l; exacts [hi, hj, hk])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at n
    have hm : -1 = (1 : ℝ) ∨ (-1 : ℝ) = -1 := Or.inr rfl
    have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact near_combo hK (n 1 1 1 hp hp hp) (n 1 (-1) 1 hp hm hp) (s := 1 / 4) (t := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by module)
    · exact near_combo hK (n (-1) (-1) (-1) hm hm hm) (n 1 (-1) (-1) hp hm hm) (s := 1 / 4) (t := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by module)
    · exact near_combo hK (n 1 1 1 hp hp hp) (n (-1) 1 1 hm hp hp) (s := 1 / 4) (t := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by module)
    · exact near_combo hK (n (-1) (-1) (-1) hm hm hm) (n (-1) 1 (-1) hm hp hm) (s := 1 / 4) (t := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by module)
  obtain ⟨y, hy, hyd⟩ := hy
  refine ⟨y, hy, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (near_coord (hf.1 0) hσ hyd)
    rw [Matrix.cons_val_zero, inner_in_basis]
    linear_combination -(3 * w / 8) * hσ2
  · refine le_trans (le_of_eq ?_) (near_coord (hf.1 1) hτ hyd)
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, inner_in_basis]
    linear_combination -(3 * w / 8) * hτ2

namespace SectionShadow

/-! ### Affine fields -/

/-- The coordinates in the frame `f 0`, `f 1`, `f 0 × f 1`. -/
theorem frame_coord {f : Fin 2 → ℝ³} (hf : Orthonormal ℝ f) (x : ℝ³) :
    x = ⟪f 0, x⟫ • f 0 + ⟪f 1, x⟫ • f 1 + ⟪Minimality.cross (f 0) (f 1), x⟫ • Minimality.cross (f 0) (f 1) := by
  set u := Minimality.cross (f 0) (f 1) with hu
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (frameMat_mem_SO3 _ _ (inner_self_one hf 0) (inner_self_one hf 1) (inner_01 hf))).1
  have h3 : ∀ i j, f 0 i * f 0 j + f 1 i * f 1 j + u i * u j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun h2 i) j
    rw [Matrix.one_apply] at this
    rw [← this]
    fin_cases i <;> fin_cases j <;> simp [frameMat, Matrix.mul_apply, Fin.sum_univ_three, hu]
  ext i
  have k0 := h3 i 0
  have k1 := h3 i 1
  have k2 := h3 i 2
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have : x i = x 0 * (if i = 0 then 1 else 0) + x 1 * (if i = 1 then 1 else 0) + x 2 * (if i = 2 then 1 else 0) := by
    fin_cases i <;> simp
  rw [this]
  linear_combination -(x 0) * k0 - x 1 * k1 - x 2 * k2

/-- A linear map whose form is zero on the plane of the screen looks like a rotation there. -/
theorem exists_turn {N : ℝ³ →ₗ[ℝ] ℝ³} {f : Fin 2 → ℝ³} (hf : Orthonormal ℝ f) (h0 : ⟪f 0, N (f 0)⟫ = 0)
    (h1 : ⟪f 1, N (f 1)⟫ = 0) (h01 : ⟪f 0, N (f 1)⟫ + ⟪f 1, N (f 0)⟫ = 0) :
    ∃ w : ℝ³, ∀ i x, ⟪f i, N x⟫ = ⟪f i, Minimality.cross w x⟫ := by
  have a00 := inner_self_one hf 0
  have a11 := inner_self_one hf 1
  have a01 := inner_01 hf
  set u := Minimality.cross (f 0) (f 1) with hu
  have hx : ∀ x : ℝ³, x = ⟪f 0, x⟫ • f 0 + ⟪f 1, x⟫ • f 1 + ⟪u, x⟫ • u := frame_coord hf
  have hN : ∀ g x : ℝ³, ⟪g, N x⟫ = ⟪f 0, x⟫ * ⟪g, N (f 0)⟫ + ⟪f 1, x⟫ * ⟪g, N (f 1)⟫ + ⟪u, x⟫ * ⟪g, N u⟫ := by
    intro g x
    conv_lhs => rw [hx x]
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
  set α := -⟪f 1, N u⟫
  set β := ⟪f 0, N u⟫
  set γ := ⟪f 1, N (f 0)⟫
  refine ⟨α • f 0 + β • f 1 + γ • u, fun i x => ?_⟩
  have c0 : ⟪f 0, Minimality.cross (α • f 0 + β • f 1 + γ • u) x⟫ = β * ⟪u, x⟫ - γ * ⟪f 1, x⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at a00 a01
    simp only [hu, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination γ * (f 0 0 * x 0 + f 0 1 * x 1 + f 0 2 * x 2) * a01 -
      γ * (f 1 0 * x 0 + f 1 1 * x 1 + f 1 2 * x 2) * a00
  have c1 : ⟪f 1, Minimality.cross (α • f 0 + β • f 1 + γ • u) x⟫ = -α * ⟪u, x⟫ + γ * ⟪f 0, x⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at a11 a01
    simp only [hu, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination γ * (f 0 0 * x 0 + f 0 1 * x 1 + f 0 2 * x 2) * a11 -
      γ * (f 1 0 * x 0 + f 1 1 * x 1 + f 1 2 * x 2) * a01
  fin_cases i
  · change ⟪f 0, N x⟫ = ⟪f 0, _⟫
    rw [c0, hN, h0]
    linear_combination ⟪f 1, x⟫ * h01
  · change ⟪f 1, N x⟫ = ⟪f 1, _⟫
    rw [c1, hN, h1]
    ring

/-- A linear function is smaller at an inner point than its maximum. -/
theorem inner_lt_of_interior {V : Finset ℝ³} {m x y : ℝ³} (hm : m ≠ 0) (hx : ∀ q ∈ V, ⟪m, q⟫ ≤ ⟪m, x⟫)
    (hy : y ∈ interior (convexHull ℝ (V : Set ℝ³))) : ⟪m, y⟫ < ⟪m, x⟫ := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have h1 : y + (ρ / 2 / ‖m‖) • m ∈ convexHull ℝ (V : Set ℝ³) := by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
    linarith
  obtain ⟨q, hq, h2⟩ := exists_inner_ge_of_mem_convexHull h1 m
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have : 0 < ρ / 2 / ‖m‖ * ‖m‖ ^ 2 := by positivity
  linarith [hx q hq]

/-- An inner point is the center of a ball in the solid, in the form of support functions. -/
theorem exists_disc {V : Finset ℝ³} {z : ℝ³} (hz : z ∈ interior (convexHull ℝ (V : Set ℝ³))) :
    ∃ ρ > 0, ∀ m : ℝ³, ∃ q ∈ V, ⟪m, z⟫ + ρ * ‖m‖ ≤ ⟪m, q⟫ := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine ⟨ρ / 2, by positivity, fun m => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨q, hq, h⟩ := exists_inner_ge_of_mem_convexHull (interior_subset hz) 0
    exact ⟨q, hq, by simp⟩
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have h1 : z + (ρ / 2 / ‖m‖) • m ∈ convexHull ℝ (V : Set ℝ³) := by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
    linarith
  obtain ⟨q, hq, h2⟩ := exists_inner_ge_of_mem_convexHull h1 m
  refine ⟨q, hq, le_trans (le_of_eq ?_) h2⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- A vector perpendicular to `f 0 × f 1` is in the plane of the screen. -/
theorem mem_plane {f : Fin 2 → ℝ³} (hf : Orthonormal ℝ f) {m : ℝ³} (hm : ⟪m, Minimality.cross (f 0) (f 1)⟫ = 0) :
    m = ⟪f 0, m⟫ • f 0 + ⟪f 1, m⟫ • f 1 := by
  have h := frame_coord hf m
  rwa [real_inner_comm m (Minimality.cross _ _), hm, zero_smul, add_zero] at h

end SectionShadow

open SectionShadow in
theorem inwardAffineFieldIsLocallyRupert : InwardAffineFieldIsLocallyRupert := by
  intro V M v P hin hP hM
  refine HasInwardMotion.isLocallyRupert ?_
  rcases V.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨1, one_mem _, 0, 0, by simp [FirstOrderInward]⟩
  obtain ⟨t0, -, hz⟩ := hin x0 hx0
  set z := x0 + t0 • (M x0 + v)
  -- the symmetric part
  set A : ℝ³ →ₗ[ℝ] ℝ³ := M + LinearMap.adjoint M with hA
  have hAi : ∀ x y, ⟪x, A y⟫ = ⟪x, M y⟫ + ⟪y, M x⟫ := fun x y => by
    rw [hA, LinearMap.add_apply, inner_add_right, LinearMap.adjoint_inner_right, real_inner_comm y]
  have hAs : A.IsSymmetric := fun x y => by
    rw [real_inner_comm, hAi, hAi, add_comm]
  obtain ⟨f, μ, hf, h0, h1, h01, hμ⟩ := exists_circular_section hAs
  have hμ0 : 0 ≤ μ := by
    obtain ⟨w, hw, hw0, hle⟩ := hμ P hP
    rw [hAi] at hle
    have h2 := hM w hw
    have h3 : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.mpr hw0; positivity
    by_contra hc
    nlinarith only [hle, h2, h3, hc]
  let N : ℝ³ →ₗ[ℝ] ℝ³ := M - (μ / 2) • LinearMap.id
  have hN : ∀ x, N x = M x - (μ / 2) • x := fun x => rfl
  rw [hAi] at h0 h1 h01
  obtain ⟨w, hw⟩ := exists_turn (N := N) hf
    (by rw [hN, inner_sub_right, real_inner_smul_right, inner_self_one hf]; linarith)
    (by rw [hN, inner_sub_right, real_inner_smul_right, inner_self_one hf]; linarith)
    (by rw [hN, hN, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_01 hf,
      inner_10 hf]; linarith)
  obtain ⟨ρ, hρ, hdisc⟩ := exists_disc hz
  have hu : Minimality.cross (f 0) (f 1) ≠ 0 := by
    intro h
    have h3 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp
      (frameMat_mem_SO3 _ _ (inner_self_one hf 0) (inner_self_one hf 1) (inner_01 hf))).1
    have h4 := congrFun (congrFun h3 2) 2
    simp [frameMat, Matrix.mul_apply, Fin.sum_univ_three, h] at h4
  refine hasInwardMotion_of_screen (w := w) (τ := v + (μ / 2) • z) hu (fun _ _ => ⟨z, ρ, hρ, fun m _ => hdisc m⟩) ?_
  intro x hx m hm hm0 hmax
  obtain ⟨t, ht, hxt⟩ := hin x hx
  have h2 := inner_lt_of_interior hm0 hmax hxt
  have h3 := inner_lt_of_interior hm0 hmax hz
  have h4 : ⟪m, M x + v⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right] at h2
    by_contra hc
    linarith only [h2, mul_nonneg ht.le (not_lt.mp hc)]
  have h5 : ⟪m, Minimality.cross w x⟫ = ⟪m, N x⟫ := by
    conv_lhs => rw [mem_plane hf hm]
    conv_rhs => rw [mem_plane hf hm]
    simp only [inner_add_left, real_inner_smul_left, hw]
  change ⟪m, Minimality.cross w x + (v + (μ / 2) • z)⟫ < 0
  rw [inner_add_right, h5, hN, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [inner_add_right] at h4
  linarith only [h4, mul_nonneg hμ0 (sub_pos.mpr h3).le]

end MinimalityExtra
