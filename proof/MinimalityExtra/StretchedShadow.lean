module

public import MinimalityExtra.SectionShadow
public import MinimalityExtra
public import Rupert.Equivalences.RupertEquivRupertSet

/-!
# A stretched shadow that fits

Proof of `RupertIffAStretchedShadowFits`, and the same for two different point sets (`isRupertPair_iff_stretchedShadowFits`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace StretchedShadow

open SectionShadow Minimality

/-- The rows of a rotation are the axes of its screen. -/
theorem exists_axes {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) :
    ∃ e : Fin 2 → ℝ³, Orthonormal ℝ e ∧ ∀ x, proj_xy (R.toEuclideanLin x) = screen e x := by
  have hR' : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have h : ∀ i j : Fin 3, ∑ k, R i k * R j k = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hR' i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨fun i => WithLp.toLp 2 (R i.castSucc), ?_, fun x => ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have := h j.castSucc i.castSucc
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [this]
    simp [eq_comm]
  · ext i
    rw [screen_apply]
    fin_cases i <;>
      simp [proj_xy, Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.inner_apply, mul_comm]

theorem screen_pair (r f q : ℝ³) : screen ![r, f] q = !₂[⟪r, q⟫, ⟪f, q⟫] := by
  ext i; fin_cases i <;> rfl

theorem orthonormal_pair {r f : ℝ³} (hr : ‖r‖ = 1) (hf : ‖f‖ = 1) (h : ⟪r, f⟫ = 0) : Orthonormal ℝ ![r, f] := by
  rw [orthonormal_iff_ite]
  have h' : ⟪f, r⟫ = 0 := by rw [real_inner_comm]; exact h
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hr, hf, h, h']

/-- The Rupert property of the two hulls, with screens given by their axes. -/
theorem isRupertPair_iff_screens (S K : Finset ℝ³) :
    IsRupertPair (convexHull ℝ (K : Set ℝ³)) (convexHull ℝ (S : Set ℝ³)) ↔
      ∃ e f : Fin 2 → ℝ³, Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ ∃ t : ℝ², ∀ x ∈ K,
        t + screen e x ∈ interior (convexHull ℝ (screen f '' (S : Set ℝ³))) := by
  constructor
  · rintro ⟨R, hR, t, Q, hQ, h⟩
    obtain ⟨e, he, hRe⟩ := exists_axes hR
    obtain ⟨f, hf, hQf⟩ := exists_axes hQ
    refine ⟨e, f, he, hf, t, fun x hx => ?_⟩
    have hO : {p | ∃ q ∈ convexHull ℝ (S : Set ℝ³), proj_xy (Q.toEuclideanLin q) = p} =
        convexHull ℝ (screen f '' (S : Set ℝ³)) := by
      rw [← (screen f).image_convexHull]
      ext p; simp only [hQf]; rfl
    dsimp only at h
    rw [hO] at h
    exact h (subset_closure ⟨x, subset_convexHull ℝ _ hx, by rw [hRe]⟩)
  · rintro ⟨e, f, he, hf, t, h⟩
    obtain ⟨R, hR, hRe⟩ := exists_rotation he
    obtain ⟨Q, hQ, hQf⟩ := exists_rotation hf
    refine ⟨R, hR, t, Q, hQ, ?_⟩
    dsimp only
    have hO : {p | ∃ q ∈ convexHull ℝ (S : Set ℝ³), proj_xy (Q.toEuclideanLin q) = p} =
        convexHull ℝ (screen f '' (S : Set ℝ³)) := by
      rw [← (screen f).image_convexHull]
      ext p; simp only [hQf]; rfl
    let g : ℝ³ →ᵃ[ℝ] ℝ² := (screen e).toAffineMap + AffineMap.const ℝ ℝ³ t
    have hg : ∀ x, g x = t + screen e x := fun x => add_comm _ _
    have hI : {p | ∃ q ∈ convexHull ℝ (K : Set ℝ³), t + proj_xy (R.toEuclideanLin q) = p} =
        convexHull ℝ (g '' (K : Set ℝ³)) := by
      rw [← g.image_convexHull]
      ext p; simp only [hRe, Set.mem_image, hg, Set.mem_ofPred_eq]
    rw [hO, hI, ((K.finite_toSet.image g).isClosed_convexHull ℝ).closure_eq]
    refine convexHull_min ?_ (convex_convexHull ℝ _).interior
    rintro _ ⟨x, hx, rfl⟩
    rw [hg]
    exact h x hx

/-- The turn of the screen that takes the horizontal axis to `(β, α)`. -/
noncomputable def turn (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) : ℝ² ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[β * x 0 - α * x 1, α * x 0 + β * x 1]
      invFun := fun y => !₂[β * y 0 + α * y 1, -α * y 0 + β * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * h
        · linear_combination x 1 * h
      right_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination x 0 * h
        · linear_combination x 1 * h }

theorem turn_screen (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (e : Fin 2 → ℝ³) (x : ℝ³) :
    turn α β h (screen e x) = screen ![β • e 0 - α • e 1, α • e 0 + β • e 1] x := by
  ext i
  fin_cases i <;> simp [turn, screen_apply, inner_add_left, inner_sub_left, real_inner_smul_left]

theorem orthonormal_turn (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) :
    Orthonormal ℝ ![β • e 0 - α • e 1, α • e 0 + β • e 1] := by
  have h0 := inner_self_one he 0
  have h1 := inner_self_one he 1
  have h01 := inner_01 he
  have h10 := inner_10 he
  have n : ∀ v : ℝ³, ⟪v, v⟫ = 1 → ‖v‖ = 1 := fun v hv => by
    rw [norm_eq_sqrt_real_inner, hv, Real.sqrt_one]
  refine orthonormal_pair (n _ ?_) (n _ ?_) ?_ <;>
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h0, h1, h01, h10]
  · linear_combination h
  · linear_combination h
  · ring

/-- A passage gives a stretched shadow that fits. -/
theorem fits_of_passage {S K : Finset ℝ³} (hS : (interior (convexHull ℝ (S : Set ℝ³))).Nonempty)
    {e e' : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e') (t : ℝ²)
    (h : ∀ x ∈ K, t + screen e x ∈ interior (convexHull ℝ (screen e' '' (S : Set ℝ³)))) : StretchedShadowFits S K := by
  have hne : S.Nonempty := by
    have := hS.mono interior_subset
    simpa using this
  -- a longest diagonal of the outer shadow
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := (S ×ˢ S).exists_max_image
    (fun p => (⟪e' 0, p.2 - p.1⟫) ^ 2 + (⟪e' 1, p.2 - p.1⟫) ^ 2) (hne.product hne)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  set x := ⟪e' 0, b - a⟫ with hx
  set y := ⟪e' 1, b - a⟫ with hy
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra hc
    have h1 : ∀ p ∈ S, screen e' p = screen e' a := by
      intro p hp
      have := hmax (a, p) (Finset.mem_product.2 ⟨ha, hp⟩)
      simp only at this
      have h0 : ⟪e' 0, p - a⟫ = 0 := by
        nlinarith [sq_nonneg (⟪e' 0, p - a⟫), sq_nonneg (⟪e' 1, p - a⟫)]
      have h1 : ⟪e' 1, p - a⟫ = 0 := by
        nlinarith [sq_nonneg (⟪e' 0, p - a⟫), sq_nonneg (⟪e' 1, p - a⟫)]
      rw [inner_sub_right, sub_eq_zero] at h0 h1
      ext i
      rw [screen_apply, screen_apply]
      fin_cases i
      · exact h0
      · exact h1
    obtain ⟨z, hz⟩ := hS
    have hz' := screen_mem_interior he' hz
    have hsub : screen e' '' convexHull ℝ (S : Set ℝ³) ⊆ {screen e' a} := by
      rw [(screen e').image_convexHull]
      refine convexHull_min ?_ (convex_singleton _)
      rintro _ ⟨p, hp, rfl⟩
      exact h1 p hp
    have := interior_mono hsub hz'
    rw [interior_singleton] at this
    exact this
  set L := √(x ^ 2 + y ^ 2) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 hpos
  have hL2 : L ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  have hαβ : (x / L) ^ 2 + (y / L) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hL2, div_self hpos.ne']
  set ρ := turn (x / L) (y / L) hαβ with hρ
  set r := (y / L) • e' 0 - (x / L) • e' 1 with hr
  set f := (x / L) • e' 0 + (y / L) • e' 1 with hf
  set s := (y / L) • e 0 - (x / L) • e 1 with hs
  set g := (x / L) • e 0 + (y / L) • e 1 with hg
  have hrf : Orthonormal ℝ ![r, f] := orthonormal_turn _ _ hαβ he'
  have hsg : Orthonormal ℝ ![s, g] := orthonormal_turn _ _ hαβ he
  have hrab : ⟪r, b - a⟫ = 0 := by
    rw [hr, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hx, ← hy]; ring
  have hfab : ⟪f, b - a⟫ = L := by
    rw [hf, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hx, ← hy]
    field_simp
    linear_combination -hL2
  -- the passage, turned
  set D := convexHull ℝ (screen ![r, f] '' (S : Set ℝ³)) with hD
  have hDρ : D = ρ '' convexHull ℝ (screen e' '' (S : Set ℝ³)) := by
    have := (ρ.toLinearEquiv.toLinearMap).image_convexHull (screen e' '' (S : Set ℝ³))
    rw [hD]
    refine Eq.trans ?_ this.symm
    rw [Set.image_image]
    congr 1
    exact Set.image_congr fun q _ => (turn_screen _ _ hαβ e' q).symm
  have hin : ∀ p ∈ K, ρ t + screen ![s, g] p ∈ interior D := by
    intro p hp
    have e1 : ρ t + screen ![s, g] p = ρ (t + screen e p) := by
      rw [map_add, hρ, turn_screen]
    have e2 : interior D = ρ '' interior (convexHull ℝ (screen e' '' (S : Set ℝ³))) := by
      rw [hDρ]; exact (ρ.toHomeomorph.image_interior _).symm
    rw [e1, e2]
    exact Set.mem_image_of_mem _ (h p hp)
  set c := ρ t 0 with hc
  set d := ρ t 1 with hd
  have hpt : ∀ p, ρ t + screen ![s, g] p = !₂[⟪s, p⟫ + c, ⟪g, p⟫ + d] := by
    intro p
    ext i
    rw [PiLp.add_apply, screen_apply]
    fin_cases i <;> simp [hc, hd, add_comm]
  -- the diagonal bounds the heights
  have hdiag : ∀ p ∈ S, ∀ q ∈ S, ⟪r, p - q⟫ ^ 2 + ⟪f, p - q⟫ ^ 2 ≤ ⟪f, b - a⟫ ^ 2 := by
    intro p hp q hq
    have := hmax (q, p) (Finset.mem_product.2 ⟨hq, hp⟩)
    change ⟪e' 0, p - q⟫ ^ 2 + ⟪e' 1, p - q⟫ ^ 2 ≤ x ^ 2 + y ^ 2 at this
    rw [hfab, hL2]
    refine le_trans (le_of_eq ?_) this
    rw [hr, hf, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    linear_combination (⟪e' 0, p - q⟫ ^ 2 + ⟪e' 1, p - q⟫ ^ 2) * hαβ
  have hstrip : D ⊆ {z : ℝ² | ⟪f, a⟫ ≤ z 1 ∧ z 1 ≤ ⟪f, b⟫} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have h1 := hdiag q hq a ha
      have h2 := hdiag b hb q hq
      rw [hfab] at h1 h2
      have h3 : ⟪f, q - a⟫ ^ 2 ≤ L ^ 2 := by nlinarith [sq_nonneg ⟪r, q - a⟫]
      have h4 : ⟪f, b - q⟫ ^ 2 ≤ L ^ 2 := by nlinarith [sq_nonneg ⟪r, b - q⟫]
      have h5 := abs_le_of_sq_le_sq' h3 hL0.le
      have h6 := abs_le_of_sq_le_sq' h4 hL0.le
      rw [inner_sub_right] at h5 h6 hfab
      simp only [Set.mem_ofPred_eq, screen_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    · exact (convex_Ici (⟪f, a⟫)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1) |>.inter
        ((convex_Iic (⟪f, b⟫)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1))
  have hstrict : ∀ z ∈ interior D, ⟪f, a⟫ < z 1 ∧ z 1 < ⟪f, b⟫ := by
    intro z hz
    have hc : Filter.Tendsto (fun δ : ℝ => z + δ • screen ![r, f] f) (nhds 0) (nhds z) := by
      have : Continuous (fun δ : ℝ => z + δ • screen ![r, f] f) := by fun_prop
      simpa using this.tendsto 0
    have hev := hc.eventually (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hff : ‖f‖ = 1 := hrf.1 1
    have key : ∀ δ : ℝ, |δ| < ε → ⟪f, a⟫ ≤ z 1 + δ ∧ z 1 + δ ≤ ⟪f, b⟫ := by
      intro δ hδ
      have := hstrip (hball (y := δ) (by simpa using hδ))
      simpa [screen_apply, hff] using this
    have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have h1 := key (ε / 2) hε2
    have h2 := key (-(ε / 2)) (by rwa [abs_neg])
    constructor <;> linarith [h1.2, h2.1]
  -- stretch a little
  have hstretch : ∀ᶠ l in nhds (1 : ℝ), ∀ p ∈ K, !₂[l * (⟪s, p⟫ + c), ⟪g, p⟫ + d] ∈ interior D := by
    refine (Filter.eventually_all_finset K).2 fun p hp => ?_
    have hcont : Continuous (fun l : ℝ => !₂[l * (⟪s, p⟫ + c), ⟪g, p⟫ + d]) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_id.mul continuous_const
      · exact continuous_const
    refine hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds ?_)
    rw [one_mul, ← hpt]
    exact hin p hp
  obtain ⟨l, hl, hl1⟩ := ((hstretch.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (1 : ℝ))
    (s := Set.Ioi 1))).exists
  have hl1' : (1 : ℝ) < l := hl1
  have hg1 : ‖g‖ = 1 := hsg.1 1
  have hs1 : ‖s‖ = 1 := hsg.1 0
  have hgs : ⟪g, s⟫ = 0 := inner_10 hsg
  refine ⟨r, f, hrf, a, ha, b, hb, ?_, hdiag, g, l • s, hg1, ?_, ?_, l * c, d, ?_, ?_⟩
  · rw [inner_sub_right, sub_eq_zero] at hrab; exact hrab.symm
  · rw [real_inner_smul_right, hgs, mul_zero]
  · rw [norm_smul, hs1, mul_one, Real.norm_of_nonneg (by linarith)]; exact hl1'
  · intro p hp q hq
    have h1 := (hstrict _ (hin p hp)).2
    have h2 := (hstrict _ (hin q hq)).1
    rw [hpt] at h1 h2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
    rw [inner_sub_right, inner_sub_right]
    linarith
  · intro p hp
    have e1 : (fun q => !₂[⟪r, q⟫, ⟪f, q⟫]) = screen ![r, f] := funext fun q => (screen_pair r f q).symm
    rw [e1, real_inner_smul_left, ← mul_add]
    exact interior_subset (hl p hp)

/-- A stretched shadow that fits gives a passage. -/
theorem passage_of_fits {S K : Finset ℝ³} (hS : (interior (convexHull ℝ (S : Set ℝ³))).Nonempty)
    (h : StretchedShadowFits S K) :
    ∃ e e' : Fin 2 → ℝ³, Orthonormal ℝ e ∧ Orthonormal ℝ e' ∧ ∃ t : ℝ², ∀ x ∈ K,
      t + screen e x ∈ interior (convexHull ℝ (screen e' '' (S : Set ℝ³))) := by
  obtain ⟨r, f, hrf, a, ha, b, hb, hr, hdiag, g, s, hg, hgs, hs, c, d, hh, hfit⟩ := h
  have e1 : (fun q => !₂[⟪r, q⟫, ⟪f, q⟫]) = screen ![r, f] := funext fun q => (screen_pair r f q).symm
  rw [e1] at hfit
  set D := convexHull ℝ (screen ![r, f] '' (S : Set ℝ³)) with hD
  have hs0 : 0 < ‖s‖ := by linarith
  have hsg : ⟪s, g⟫ = 0 := by rw [real_inner_comm]; exact hgs
  -- the screen with the horizontal axis along `μ s`, where `‖μ s‖ = 1`
  have screenOf : ∀ μ : ℝ, 0 ≤ μ → μ * ‖s‖ = 1 → Orthonormal ℝ ![μ • s, g] := fun μ hμ h1 =>
    orthonormal_pair (by rw [norm_smul, Real.norm_of_nonneg hμ, h1]) hg (by rw [real_inner_smul_left, hsg, mul_zero])
  have hval : ∀ (μ : ℝ) (x : ℝ³), screen ![μ • s, g] x = !₂[μ * ⟪s, x⟫, ⟪g, x⟫] := by
    intro μ x; rw [screen_pair, real_inner_smul_left]
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨_, _, screenOf ‖s‖⁻¹ (by positivity) (inv_mul_cancel₀ hs0.ne'), hrf, 0, by simp⟩
  -- an inner point of the outer shadow
  obtain ⟨z, hz⟩ := hS
  set Z := screen ![r, f] z with hZ
  have hZD : Z ∈ interior D := by
    have := screen_mem_interior hrf hz
    rwa [(screen ![r, f]).image_convexHull] at this
  set x0 := ⟪r, a⟫ with hx0
  set H := ⟪f, b - a⟫ with hH
  have hHfab : H = ⟪f, b⟫ - ⟪f, a⟫ := by rw [hH, inner_sub_right]
  obtain ⟨pm, hpm, hmin⟩ := K.exists_min_image (fun p => ⟪g, p⟫) hK
  obtain ⟨pM, hpM, hmax⟩ := K.exists_max_image (fun p => ⟪g, p⟫) hK
  set m := ⟪g, pm⟫ with hm
  set M := ⟪g, pM⟫ with hM
  have hMm : M - m < H := by
    have := hh pM hpM pm hpm
    rwa [inner_sub_right] at this
  have hH0 : 0 < H := by
    have := hmin pM hpM
    linarith
  -- heights of the outer shadow
  have hstrip : ∀ q ∈ S, ⟪f, a⟫ ≤ ⟪f, q⟫ ∧ ⟪f, q⟫ ≤ ⟪f, b⟫ := by
    intro q hq
    have h1 := hdiag q hq a ha
    have h2 := hdiag b hb q hq
    have h3 : ⟪f, q - a⟫ ^ 2 ≤ H ^ 2 := by nlinarith [sq_nonneg ⟪r, q - a⟫]
    have h4 : ⟪f, b - q⟫ ^ 2 ≤ H ^ 2 := by nlinarith [sq_nonneg ⟪r, b - q⟫]
    have h5 := abs_le_of_sq_le_sq' h3 hH0.le
    have h6 := abs_le_of_sq_le_sq' h4 hH0.le
    rw [inner_sub_right] at h5 h6
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  have hZ1 : ⟪f, a⟫ ≤ Z 1 ∧ Z 1 ≤ ⟪f, b⟫ := by
    have hsub : D ⊆ {w : ℝ² | ⟪f, a⟫ ≤ w 1 ∧ w 1 ≤ ⟪f, b⟫} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact hstrip q hq
      · exact (convex_Ici (⟪f, a⟫)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1) |>.inter
          ((convex_Iic (⟪f, b⟫)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1))
    exact hsub (interior_subset hZD)
  -- the diagonal
  have hseg : ∀ y, ⟪f, a⟫ ≤ y → y ≤ ⟪f, b⟫ → !₂[x0, y] ∈ D := by
    intro y hy1 hy2
    have hA : screen ![r, f] a ∈ D := subset_convexHull ℝ _ ⟨a, ha, rfl⟩
    have hB : screen ![r, f] b ∈ D := subset_convexHull ℝ _ ⟨b, hb, rfl⟩
    have hθ0 : 0 ≤ (y - ⟪f, a⟫) / H := div_nonneg (by linarith) hH0.le
    have hθ1 : (y - ⟪f, a⟫) / H ≤ 1 := (div_le_one hH0).2 (by linarith)
    have := (convex_convexHull ℝ (screen ![r, f] '' (S : Set ℝ³))) hA hB (sub_nonneg.2 hθ1) hθ0 (by ring)
    refine Set.mem_of_eq_of_mem ?_ this
    rw [screen_pair, screen_pair, ← hr, ← hx0]
    ext i
    fin_cases i
    · simp; ring
    · simp
      field_simp
      linear_combination (y - ⟪f, a⟫) * hHfab
  -- the inner shadow squashed to a segment fits strictly
  set ε := (H - (M - m)) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set d1 := (⟪f, a⟫ + ⟪f, b⟫) / 2 - (M + m) / 2 with hd1
  set l := ε / (H + ε) with hl
  have hl0 : 0 < l := div_pos hε0 (by linarith)
  have hl1 : l < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set c1 := (1 - l) * x0 + l * Z 0 with hc1
  have hz0 : ∀ p ∈ K, !₂[c1, ⟪g, p⟫ + d1] ∈ interior D := by
    intro p hp
    have h1 := hmin p hp
    have h2 := hmax p hp
    set u := ⟪g, p⟫ + d1 with hu
    have hu1 : ⟪f, a⟫ + ε ≤ u := by linarith
    have hu2 : u ≤ ⟪f, b⟫ - ε := by linarith
    set y := (u - l * Z 1) / (1 - l) with hy
    have h1l : 0 < 1 - l := by linarith
    have hlε : l / (1 - l) = ε / H := by
      have : H + ε ≠ 0 := by linarith
      rw [hl, one_sub_div this, div_div_div_cancel_right₀ this, add_sub_cancel_right]
    have hyu : y - u = ε / H * (u - Z 1) := by
      rw [← hlε, hy]
      field_simp
      ring
    have hb1 : ε / H * (u - Z 1) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hH0]
      exact mul_le_mul_of_nonneg_left (by linarith [hZ1.1, hZ1.2]) hε0.le
    have hb2 : -ε ≤ ε / H * (u - Z 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hH0, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hZ1.1, hZ1.2]) hε0.le
    have hyD := hseg y (by linarith) (by linarith)
    have := (convex_convexHull ℝ (screen ![r, f] '' (S : Set ℝ³))).combo_self_interior_mem_interior hyD hZD
      h1l.le hl0 (by ring)
    refine Set.mem_of_eq_of_mem ?_ this
    ext i
    fin_cases i
    · simp [hc1]
    · simp [hy]
      field_simp
      ring
  -- mix with the weak fit, keeping the width more than 1
  set η := (‖s‖ - 1) / (2 * ‖s‖) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set k := (1 - η) * ‖s‖ with hk
  have hk1 : 1 < k := by
    have : k = (‖s‖ + 1) / 2 := by rw [hk, hη]; field_simp; ring
    linarith
  have h1η : 0 ≤ 1 - η := by linarith
  have hmix : ∀ p ∈ K,
      !₂[(1 - η) * (⟪s, p⟫ + c) + η * c1, ⟪g, p⟫ + ((1 - η) * d + η * d1)] ∈ interior D := by
    intro p hp
    have := (convex_convexHull ℝ (screen ![r, f] '' (S : Set ℝ³))).combo_self_interior_mem_interior (hfit p hp) (hz0 p hp)
      h1η hη0 (by ring)
    refine Set.mem_of_eq_of_mem ?_ this
    ext i
    fin_cases i
    · simp
    · simp; ring
  -- and then with the segment again, until the width is true
  set ν := k⁻¹ with hν
  have hν0 : 0 < ν := inv_pos.2 (by linarith)
  have hν1 : ν < 1 := inv_lt_one_of_one_lt₀ hk1
  have hμ : ν * (1 - η) * ‖s‖ = 1 := by
    rw [mul_assoc, ← hk, hν, inv_mul_cancel₀ (by linarith)]
  refine ⟨_, _, screenOf (ν * (1 - η)) (mul_nonneg hν0.le h1η) hμ, hrf,
    !₂[ν * ((1 - η) * c + η * c1) + (1 - ν) * c1, ν * ((1 - η) * d + η * d1) + (1 - ν) * d1], fun p hp => ?_⟩
  have := (convex_convexHull ℝ (screen ![r, f] '' (S : Set ℝ³))).interior (hmix p hp) (hz0 p hp) hν0.le
    (sub_nonneg.2 hν1.le) (by ring)
  refine Set.mem_of_eq_of_mem ?_ this
  rw [hval]
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

end StretchedShadow

open StretchedShadow in
/-- The version with two point sets: the hull of `K` passes through the hull of `S`. -/
theorem isRupertPair_iff_stretchedShadowFits (S K : Finset ℝ³) (hS : (interior (convexHull ℝ (S : Set ℝ³))).Nonempty) :
    IsRupertPair (convexHull ℝ (K : Set ℝ³)) (convexHull ℝ (S : Set ℝ³)) ↔ StretchedShadowFits S K := by
  rw [isRupertPair_iff_screens]
  constructor
  · rintro ⟨e, e', he, he', t, h⟩
    exact fits_of_passage hS he he' t h
  · exact passage_of_fits hS

theorem interior_nonempty_of_not_coplanar {V : Finset ℝ³} (h : ¬ Coplanar ℝ (V : Set ℝ³)) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hne : (V : Set ℝ³).Nonempty := by
    rcases (V : Set ℝ³).eq_empty_or_nonempty with h0 | h0
    · exact absurd (h0 ▸ coplanar_empty ℝ ℝ³) h
    · exact h0
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℝ³ ℝ³ hne]
  rw [coplanar_iff_finrank_le_two] at h
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_euclideanSpace_fin]
  omega

theorem rupertIffAStretchedShadowFits : RupertIffAStretchedShadowFits := by
  intro V hV
  rw [rupert_iff_rupert_set]
  exact isRupertPair_iff_stretchedShadowFits V V (interior_nonempty_of_not_coplanar hV)

end MinimalityExtra

end
