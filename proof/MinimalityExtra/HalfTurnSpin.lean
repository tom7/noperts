module

public import MinimalityExtra.Hinge
public import MinimalityExtra.SymmetricTricapped
public import Minimality.OctaTools
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Solids with a half-turn: the spin about the axis

`isLocallyRupert_of_spin`: The solid has a vertex `v` on a vertical axis and a horizontal lowest edge `c c'` whose midpoint is
on the axis. All other vertices are at heights between them. Look along a horizontal direction such that every
vertex right of the axis is in front of it and every vertex left of the axis is behind it. If the solid turns about the axis,
then all vertices that are not on the axis move horizontally to the inside. Before this turn by the angle `s`, tilt the
solid about the line `c c'` by an angle of size `s ^ 2`. This lowers `v`, and `c`, `c'` stay at their height. So after a shift all vertices
are strictly inside.

This passage is of second order, as in `HingeIsLocallyRupert`.

`isLocallyRupert_of_acute`: This applies if three pairs of opposite points around the axis can be named such that the horizontal
parts of three representatives form acute angles.
-/

@[expose] public section

open Filter Topology Minimality Minimality.Hinge
open scoped RealInnerProductSpace Matrix

namespace MinimalityExtra.HalfTurn

/-- The tilt about the axis `b`, followed by the turn about `a`. -/
noncomputable def spin (a b : ℝ³) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotCurve a s * rotCurve b (s ^ 2)

theorem spin_zero (a b : ℝ³) : spin a b 0 = 1 := by simp [spin, rotCurve_zero']

theorem hasDerivAt_spin (a b : ℝ³) (i j : Fin 3) :
    HasDerivAt (fun s => spin a b s i j) (crossMatrix a i j) 0 := by
  have hT : ∀ k, HasDerivAt (fun s : ℝ => rotCurve b (s ^ 2) k j) 0 0 := fun k => by
    have h1 : HasDerivAt (fun s => rotCurve b s k j) (crossMatrix b k j) ((0 : ℝ) ^ 2) := by
      simpa using hasDerivAt_rotCurve' b k j
    exact (HasDerivAt.comp (h := fun s : ℝ => s ^ 2) (0 : ℝ) h1 (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv
      (by simp)
  have h := (((hasDerivAt_rotCurve' a i 0).mul (hT 0)).add ((hasDerivAt_rotCurve' a i 1).mul (hT 1))).add
    ((hasDerivAt_rotCurve' a i 2).mul (hT 2))
  have hfun : (fun s => spin a b s i j) = fun s => rotCurve a s i 0 * rotCurve b (s ^ 2) 0 j +
      rotCurve a s i 1 * rotCurve b (s ^ 2) 1 j + rotCurve a s i 2 * rotCurve b (s ^ 2) 2 j := by
    funext s; rw [spin, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hfun]
  refine h.congr_deriv ?_
  fin_cases j <;> simp [rotCurve_zero']

theorem spin_apply (a b w : ℝ³) (s : ℝ) :
    (spin a b s).toEuclideanLin w = (rotCurve a s).toEuclideanLin ((rotCurve b (s ^ 2)).toEuclideanLin w) := by
  simp [spin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The amount by which the top is lowered, as a fraction of the height. -/
noncomputable def low (q s : ℝ) : ℝ := s ^ 4 * q / (1 + s ^ 4 * q)

theorem hasDerivAt_low (q : ℝ) : HasDerivAt (low q) 0 0 := by
  have h1 := (hasDerivAt_pow 4 (0 : ℝ)).mul_const q
  exact (h1.div (h1.const_add 1) (by simp)).congr_deriv (by simp)

theorem top_height (a₁ c₀ c₂ h s : ℝ) :
    ((spin !₂[0, a₁, 0] !₂[c₀, 0, c₂] s).toEuclideanLin !₂[0, h, 0]) 1 =
      h * (1 - 2 * low ((c₀ ^ 2 + c₂ ^ 2) / 4) s) := by
  have d1 : (1 + (s / 2 * a₁) ^ 2) ≠ 0 := by positivity
  have d2 : (1 + (s ^ 2 / 2 * c₀) ^ 2 + (s ^ 2 / 2 * c₂) ^ 2) ≠ 0 := by positivity
  have d3 : 1 + s ^ 4 * ((c₀ ^ 2 + c₂ ^ 2) / 4) ≠ 0 := by positivity
  rw [spin_apply]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [rotCurve, cayley, cayleyDen, Matrix.toLpLin_apply]
  simp [rotCurve, cayley, cayleyDen, low, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  field_simp
  ring_nf
  simp

theorem bottom_height (a₁ c₀ c₂ s : ℝ) :
    ((spin !₂[0, a₁, 0] !₂[c₀, 0, c₂] s).toEuclideanLin !₂[c₀, 0, c₂]) 1 = 0 := by
  rw [spin_apply, rotCurve_axis]
  simp [rotCurve, cayley, cayleyDen, Matrix.toLpLin_apply]

/-- The interior of a triangle with a horizontal side. -/
theorem mem_interior_triangle {S : Set ℝ²} (hS : Convex ℝ S) {h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    (h1 : !₂[0, h] ∈ S) (h2 : !₂[c, 0] ∈ S) (h3 : !₂[-c, 0] ∈ S) {z : ℝ²} (hz : 0 < z 1)
    (hz' : |z 0| * h + z 1 * c < c * h) : z ∈ interior S := by
  have ho : IsOpen {z : ℝ² | 0 < z 1 ∧ |z 0| * h + z 1 * c < c * h} := by
    exact (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {z : ℝ² | 0 < z 1}).inter
      (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {z : ℝ² | |z 0| * h + z 1 * c < c * h})
  refine interior_maximal ?_ ho ⟨hz, hz'⟩
  rintro z ⟨hz, hz'⟩
  obtain ⟨g1, g2⟩ := abs_le.1 (le_refl |z 0|)
  have hch := mul_pos hc hh
  have e : z = (z 1 / h) • !₂[0, h] + ((1 - z 1 / h + z 0 / c) / 2) • !₂[c, 0] +
      ((1 - z 1 / h - z 0 / c) / 2) • !₂[-c, 0] := by
    ext i
    fin_cases i <;> (simp; field_simp) <;> ring
  have k : ∀ t : ℝ, |t| = |z 0| → 0 ≤ (1 - z 1 / h + t / c) / 2 := fun t ht => by
    have : 1 - z 1 / h + t / c = (c * h - z 1 * c + t * h) / (c * h) := by field_simp
    rw [this]
    have h4 := (abs_le.1 (ht.le)).1
    refine div_nonneg (div_nonneg ?_ hch.le) two_pos.le
    nlinarith only [hh, hz', h4]
  rw [e]
  have k2 := k (-z 0) (abs_neg _)
  rw [neg_div, ← sub_eq_add_neg] at k2
  have := hS.sum_mem (t := Finset.univ) (w := ![z 1 / h, (1 - z 1 / h + z 0 / c) / 2, (1 - z 1 / h - z 0 / c) / 2])
    (z := ![!₂[0, h], !₂[c, 0], !₂[-c, 0]])
    (by intro i _; fin_cases i; exacts [(div_pos hz hh).le, k _ rfl, k2])
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i; exacts [h1, h2, h3])
  simpa [Fin.sum_univ_three] using this

/-- **The spin.** The axis is the second coordinate axis, and the view is along the third one. -/
theorem isLocallyRupert_of_spin (V : Finset ℝ³) {h c₀ c₂ : ℝ} (hh : 0 < h) (h0 : 0 < c₀) (h2 : 0 < c₂)
    (mv : !₂[0, h, 0] ∈ V) (mc : !₂[c₀, 0, c₂] ∈ V) (mc' : -!₂[c₀, 0, c₂] ∈ V)
    (hV : ∀ w ∈ V, w = !₂[0, h, 0] ∨ w = !₂[c₀, 0, c₂] ∨ w = -!₂[c₀, 0, c₂] ∨
      (0 < w 1 ∧ w 1 < h ∧ 0 < w 0 * w 2)) : IsLocallyRupert V := by
  classical
  set S := proj_xy '' convexHull ℝ (V : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hmem : ∀ v ∈ V, proj_xy v ∈ S := fun v hv => ⟨v, subset_convexHull ℝ _ hv, rfl⟩
  have tri : ∀ z : ℝ², 0 < z 1 → |z 0| * h + z 1 * c₀ < c₀ * h → z ∈ interior S := fun z =>
    mem_interior_triangle hSc hh h0 (by simpa [proj_xy] using hmem _ mv) (by simpa [proj_xy] using hmem _ mc)
      (by simpa [proj_xy] using hmem _ mc')
  set a : ℝ³ := !₂[0, -1, 0] with ha
  set b : ℝ³ := !₂[c₀, 0, c₂] with hb
  set k := low ((c₀ ^ 2 + c₂ ^ 2) / 4) with hk
  -- the shadow of the moved point `w`, without the shift
  set f : ℝ³ → ℝ → ℝ² := fun w s => proj_xy ((spin a b s).toEuclideanLin w) with hf
  have f0 : ∀ w, f w 0 = proj_xy w := fun w => by simp [hf, spin_zero]
  have hf' : ∀ w, HasDerivAt (f w) (proj_xy (cross a w)) 0 := fun w => by
    have := hasDerivAt_proj _ _ (hasDerivAt_spin a b) w
    rwa [crossMatrix_apply] at this
  have fi : ∀ w (i : Fin 2), HasDerivAt (fun s => f w s i) (proj_xy (cross a w) i) 0 := fun w i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf' w)
  -- the shift
  set o : ℝ → ℝ² := fun s => (-(f !₂[0, h, 0] s 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (h * k s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with ho
  have o0 : ∀ s, o s 0 = -(f !₂[0, h, 0] s 0) := fun s => by simp [ho]
  have o1 : ∀ s, o s 1 = h * k s := fun s => by simp [ho]
  have k0 : k 0 = 0 := by simp [hk, low]
  have hoz : o 0 = 0 := by
    ext i; fin_cases i
    · simp [o0, f0, proj_xy]
    · simp [o1, k0]
  have ho' : HasDerivAt o 0 0 := by
    have e1 := (fi !₂[0, h, 0] 0).neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have e2 := ((hasDerivAt_low ((c₀ ^ 2 + c₂ ^ 2) / 4)).const_mul h).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    refine (e1.add e2).congr_deriv ?_
    simp [ha, proj_xy, cross]
  -- the points off the axis
  have hoff := eventually_forall_mem_interior (V.filter fun w => 0 < w 1 ∧ w 1 < h ∧ 0 < w 0 * w 2) hSc
    (fun w s => o s + f w s) (fun w => proj_xy (cross a w))
    (fun w hw => by simpa [hoz, f0] using subset_closure (hmem w (Finset.mem_filter.1 hw).1))
    (fun w _ => ((ho'.add (hf' w)).congr_deriv (zero_add _)).hasDerivWithinAt)
    (fun w hw => by
      obtain ⟨-, w1, w1h, w02⟩ := Finset.mem_filter.1 hw
      have w2 : w 2 ≠ 0 := by rintro h; simp [h] at w02
      refine ⟨w 0 / w 2, ?_, tri _ ?_ ?_⟩
      · rw [show w 0 / w 2 = w 0 * w 2 / w 2 ^ 2 by field_simp]; positivity
      · simpa [hoz, f0, ha, proj_xy, cross] using w1
      · simp [hoz, f0, ha, proj_xy, cross, w2]
        nlinarith only [h0, w1h])
  -- the lowest edge
  have hlow : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → |o s 0 + σ * f b s 0| < c₀ * (1 - k s) := by
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ s in 𝓝[>] (0 : ℝ), |o s 0 + σ * f b s 0| < c₀ * (1 - k s) := by
      intro σ hσ
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have d0 : HasDerivAt (fun s => o s 0) 0 0 := by
        have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ho'
        exact this.congr_deriv (by simp)
      have d1 : HasDerivAt (fun s => f b s 0) (-c₂) 0 := by
        simpa [ha, hb, proj_xy, cross] using fi b 0
      have d2 : HasDerivAt (fun s => c₀ * (1 - k s) - σ * (o s 0 + σ * f b s 0)) c₂ 0 := by
        have := (((hasDerivAt_low ((c₀ ^ 2 + c₂ ^ 2) / 4)).const_sub 1).const_mul c₀).sub
          ((d0.add (d1.const_mul σ)).const_mul σ)
        refine this.congr_deriv ?_
        linear_combination c₂ * hσ2
      have z0 : c₀ * (1 - k 0) - σ * (o 0 0 + σ * f b 0 0) = 0 := by
        simp [k0, hoz, f0, hb, proj_xy, ← mul_assoc, hσ2]
      have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < c₀ * (1 - k s) - σ * (o s 0 + σ * f b s 0) := by
        have := (hasDerivAt_iff_tendsto_slope.1 d2).eventually (lt_mem_nhds h2)
        have := this.filter_mono (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun s hs => (Set.mem_Ioi.1 hs).ne'))
        filter_upwards [this, self_mem_nhdsWithin] with s hs hs0
        rw [slope_def_field, z0, sub_zero, sub_zero] at hs
        exact (div_pos_iff_of_pos_right hs0).1 hs
      have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < c₀ * (1 - k s) + σ * (o s 0 + σ * f b s 0) := by
        have hc : ContinuousAt (fun s => c₀ * (1 - k s) + σ * (o s 0 + σ * f b s 0)) 0 :=
          (((hasDerivAt_low ((c₀ ^ 2 + c₂ ^ 2) / 4)).const_sub 1).const_mul c₀).continuousAt.add
            ((d0.add (d1.const_mul σ)).const_mul σ).continuousAt
        refine (hc.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
        have : c₀ * (1 - k 0) = c₀ := by simp [k0]
        change 0 < c₀ * (1 - k 0) + σ * (o 0 0 + σ * f b 0 0)
        linarith
      filter_upwards [e1, e2] with s h1 h2
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    filter_upwards [key 1 (Or.inl rfl), key (-1) (Or.inr rfl)] with s h1 h2 σ hσ
    rcases hσ with rfl | rfl <;> assumption
  have kt : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have := (hasDerivAt_low ((c₀ ^ 2 + c₂ ^ 2) / 4)).continuousAt.tendsto
    rw [← hk, k0] at this
    exact this.mono_left nhdsWithin_le_nhds
  intro ε hε
  have hclose : ∀ i j, ∀ᶠ s in 𝓝[>] (0 : ℝ), |(spin a b s - 1) i j| < ε := fun i j => by
    have h1 := ((hasDerivAt_spin a b i j).continuousAt.tendsto.sub_const
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).abs
    simp only [spin_zero, sub_self, abs_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  have hoffset : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖o s‖ < ε := by
    have h1 := ho'.continuousAt.tendsto.norm
    rw [hoz, norm_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, hoff, hlow, hclose, hoffset, hk1⟩ := (eventually_mem_nhdsWithin.and (hoff.and (hlow.and
    ((eventually_all.2 fun i => eventually_all.2 (hclose i)).and
      (hoffset.and (kt.eventually (gt_mem_nhds one_pos))))))).exists
  have hs : 0 < s := hs
  have hk0 : 0 < k s := by rw [hk]; unfold low; positivity
  have key : ∀ v ∈ V, o s + f v s ∈ interior S := by
    intro v hv
    have fb : f b s 1 = 0 := bottom_height _ _ _ _
    have fb' : f (-b) s = -f b s := by
      simp only [hf]; ext i; fin_cases i <;> simp [proj_xy]
    rcases hV v hv with rfl | rfl | rfl | hv'
    · refine tri _ ?_ ?_
      · have : f !₂[0, h, 0] s 1 = h * (1 - 2 * k s) := top_height _ _ _ _ _
        simp only [PiLp.add_apply, o1, this]
        nlinarith only [hh, hk1]
      · have : f !₂[0, h, 0] s 1 = h * (1 - 2 * k s) := top_height _ _ _ _ _
        simp only [PiLp.add_apply, o1, o0, this, neg_add_cancel, abs_zero]
        linarith only [mul_pos (mul_pos h0 hh) hk0]
    · have := hlow 1 (Or.inl rfl)
      refine tri _ ?_ ?_
      · simp only [PiLp.add_apply, o1, fb]; nlinarith only [hh, hk0]
      · simp only [PiLp.add_apply, o1, fb]
        rw [one_mul] at this
        linarith only [mul_lt_mul_of_pos_right this hh]
    · have := hlow (-1) (Or.inr rfl)
      refine tri _ ?_ ?_
      · simp only [PiLp.add_apply, o1, fb', PiLp.neg_apply, fb]; nlinarith only [hh, hk0]
      · simp only [PiLp.add_apply, o1, fb', PiLp.neg_apply, fb]
        rw [neg_one_mul] at this
        linarith only [mul_lt_mul_of_pos_right this hh]
    · exact hoff v (Finset.mem_filter.2 ⟨hv, hv'⟩)
  refine ⟨spin a b s, Submonoid.mul_mem _ (rotCurve_mem _ _) (rotCurve_mem _ _), o s, 1,
    Submonoid.one_mem _, hclose, hoffset, ?_⟩
  have hout : {x | ∃ p ∈ convexHull ℝ (V : Set ℝ³),
      proj_xy ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin p) = x} = S := by
    simp [hS, Set.image]
  dsimp only
  rw [hout]
  let F : ℝ³ →ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (o s)).toAffineMap.comp
    (projL ∘ₗ (spin a b s).toEuclideanLin).toAffineMap
  have hF : ∀ p, F p = o s + proj_xy ((spin a b s).toEuclideanLin p) := fun p => by
    simp [F, projL_apply, vadd_eq_add]
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ F ⁻¹' interior S :=
    convexHull_min (fun v hv => by rw [Set.mem_preimage, hF]; exact key v hv)
      (hSc.interior.affine_preimage F)
  rintro _ ⟨p, hp, rfl⟩
  have := hsub hp
  rwa [Set.mem_preimage, hF] at this

/-! ### The direction of the view -/

/-- The rotation with given rows. -/
theorem exists_SO3 {a b c : ℝ³} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hc : ⟪c, c⟫ = 1) (hab : ⟪a, b⟫ = 0)
    (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) (hd : 0 < Minimality.det3 a b c) :
    ∃ R ∈ SO3, ∀ w, R.toEuclideanLin w = !₂[⟪a, w⟫, ⟪b, w⟫, ⟪c, w⟫] := by
  have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e] at ha hb hc hab hac hbc
  have hR : !![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2] ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  refine ⟨!![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2], ?_, fun w => ?_⟩
  · refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hR, ?_⟩
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 hR)
    rw [Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_one] at h1
    have h2 : 0 < (!![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2] : Matrix (Fin 3) (Fin 3) ℝ).det := by
      rw [Minimality.det3_expand] at hd
      simp [Matrix.det_fin_three]
      linarith
    nlinarith only [h1, h2]
  · ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, e]

/-- Three directions in the plane with acute angles have a first one, in the sense of rotation about `n`. -/
theorem exists_first {n c p q : ℝ³} (hc : ⟪n, c⟫ = 0) (hcp : 0 < ⟪c, p⟫) (hcq : 0 < ⟪c, q⟫) :
    ∃ A, (A = c ∨ A = p ∨ A = q) ∧ 0 ≤ Minimality.det3 n A c ∧ 0 ≤ Minimality.det3 n A p ∧
      0 ≤ Minimality.det3 n A q := by
  have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have sw : ∀ u v : ℝ³, Minimality.det3 n u v = -Minimality.det3 n v u := by
    intro u v; simp only [Minimality.det3_expand]; ring
  have sf : ∀ u : ℝ³, Minimality.det3 n u u = 0 := by intro u; simp only [Minimality.det3_expand]; ring
  have key : Minimality.det3 n c p * ⟪c, q⟫ + Minimality.det3 n p q * ⟪c, c⟫ + Minimality.det3 n q c * ⟪c, p⟫ = 0 := by
    have : Minimality.det3 n c p * ⟪c, q⟫ + Minimality.det3 n p q * ⟪c, c⟫ + Minimality.det3 n q c * ⟪c, p⟫ =
        Minimality.det3 c p q * ⟪n, c⟫ := by simp only [Minimality.det3_expand, e]; ring
    rw [this, hc, mul_zero]
  have hcc : 0 < ⟪c, c⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hcp)
  rcases le_or_gt 0 (Minimality.det3 n c p) with h1 | h1
  · rcases le_or_gt (Minimality.det3 n q c) 0 with h2 | h2
    · exact ⟨c, Or.inl rfl, (sf c).ge, h1, by rw [sw]; linarith⟩
    · refine ⟨q, Or.inr (Or.inr rfl), h2.le, ?_, (sf q).ge⟩
      by_contra h3
      rw [sw] at h3
      linarith only [key, mul_nonneg h1 hcq.le, mul_pos h2 hcp, mul_pos (by linarith : 0 < Minimality.det3 n p q) hcc]
  · rcases le_or_gt 0 (Minimality.det3 n p q) with h2 | h2
    · exact ⟨p, Or.inr (Or.inl rfl), by rw [sw]; linarith, (sf p).ge, h2⟩
    · refine ⟨q, Or.inr (Or.inr rfl), ?_, by rw [sw]; linarith, (sf q).ge⟩
      by_contra h3
      linarith only [key, mul_pos (neg_pos.2 h1) hcq, mul_pos (by linarith : 0 < -Minimality.det3 n q c) hcp, mul_pos (neg_pos.2 h2) hcc]

/-- If the horizontal parts `c`, `p`, `q` form acute angles, then some orthogonal frame `s, u` of the horizontal plane has all of them
in its first quadrant. -/
theorem exists_quadrant {n c p q : ℝ³} (hn : ⟪n, n⟫ = 1) (hc : ⟪n, c⟫ = 0) (hp : ⟪n, p⟫ = 0) (hq : ⟪n, q⟫ = 0)
    (hcp : 0 < ⟪c, p⟫) (hcq : 0 < ⟪c, q⟫) (hpq : 0 < ⟪p, q⟫) :
    ∃ s u : ℝ³, ⟪s, n⟫ = 0 ∧ ⟪u, n⟫ = 0 ∧ ⟪s, u⟫ = 0 ∧ (0 < ⟪s, c⟫ ∧ 0 < ⟪s, p⟫ ∧ 0 < ⟪s, q⟫) ∧
      0 < ⟪u, c⟫ ∧ 0 < ⟪u, p⟫ ∧ 0 < ⟪u, q⟫ := by
  have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  obtain ⟨A, hA, a1, a2, a3⟩ := exists_first hc hcp hcq
  have hcc : 0 < ⟪c, c⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hcp)
  have hpp : 0 < ⟪p, p⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hcp)
  have hqq : 0 < ⟪q, q⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hcq)
  have hnA : ⟪n, A⟫ = 0 := by rcases hA with rfl | rfl | rfl <;> assumption
  obtain ⟨b1, b2, b3⟩ : 0 < ⟪A, c⟫ ∧ 0 < ⟪A, p⟫ ∧ 0 < ⟪A, q⟫ := by
    rcases hA with rfl | rfl | rfl
    · exact ⟨hcc, hcp, hcq⟩
    · exact ⟨by rw [real_inner_comm]; exact hcp, hpp, hpq⟩
    · exact ⟨by rw [real_inner_comm]; exact hcq, by rw [real_inner_comm]; exact hpq, hqq⟩
  have J : ∀ w, ⟪Minimality.cross n A, w⟫ = Minimality.det3 n A w := fun w => rfl
  have J1 : ⟪Minimality.cross n A, n⟫ = 0 := by rw [J]; simp only [Minimality.det3_expand]; ring
  have J2 : ⟪Minimality.cross n A, A⟫ = 0 := by rw [J]; simp only [Minimality.det3_expand]; ring
  have J3 : ⟪Minimality.cross n A, Minimality.cross n A⟫ = ⟪A, A⟫ := by
    have : ⟪Minimality.cross n A, Minimality.cross n A⟫ = ⟪n, n⟫ * ⟪A, A⟫ - ⟪n, A⟫ ^ 2 := by
      simp only [e]; simp [Minimality.cross]; ring
    rw [this, hn, hnA]; ring
  have small : ∀ {a b : ℝ}, 0 < a → 0 ≤ b → ∀ {ε : ℝ}, 0 < ε → ε ≤ a / (b + 1) → ε * b < a := by
    intro a b ha hb ε hε h
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * Minimality.det3 n A c < ⟪A, c⟫ ∧
      ε * Minimality.det3 n A p < ⟪A, p⟫ ∧ ε * Minimality.det3 n A q < ⟪A, q⟫ := by
    have hε : 0 < min (⟪A, c⟫ / (Minimality.det3 n A c + 1)) (min (⟪A, p⟫ / (Minimality.det3 n A p + 1))
        (⟪A, q⟫ / (Minimality.det3 n A q + 1))) := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    exact ⟨_, hε, small b1 a1 hε (min_le_left _ _), small b2 a2 hε ((min_le_right _ _).trans (min_le_left _ _)),
      small b3 a3 hε ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hAn : ⟪A, n⟫ = 0 := by rw [real_inner_comm]; exact hnA
  have J2' : ⟪A, Minimality.cross n A⟫ = 0 := by rw [real_inner_comm]; exact J2
  refine ⟨A - ε • Minimality.cross n A, Minimality.cross n A + ε • A, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hAn, J1,
      J2, J2', J3, J]
  · ring
  · ring
  · ring
  · linarith
  · linarith
  · linarith
  · positivity
  · positivity
  · positivity

/-- **Three pairs with acute angles.** The points `±c` are the lowest ones. If the horizontal parts `c`, `p`, `q` have
positive products, the solid is locally Rupert. -/
theorem isLocallyRupert_of_acute {V : Finset ℝ³} {n c p q : ℝ³} {h zp zq : ℝ} (hn : ⟪n, n⟫ = 1) (hc : ⟪n, c⟫ = 0)
    (hp : ⟪n, p⟫ = 0) (hq : ⟪n, q⟫ = 0) (hcp : 0 < ⟪c, p⟫) (hcq : 0 < ⟪c, q⟫) (hpq : 0 < ⟪p, q⟫)
    (hz : 0 < zp) (hzh : zp < h) (hzq : 0 < zq) (hqh : zq < h)
    (hV : V = {h • n, c, -c, p + zp • n, -p + zp • n, q + zq • n, -q + zq • n}) : IsLocallyRupert V := by
  have main : ∀ s u : ℝ³, ⟪s, n⟫ = 0 → ⟪u, n⟫ = 0 → ⟪s, u⟫ = 0 → 0 < ⟪s, c⟫ ∧ 0 < ⟪s, p⟫ ∧ 0 < ⟪s, q⟫ →
      0 < ⟪u, c⟫ ∧ 0 < ⟪u, p⟫ ∧ 0 < ⟪u, q⟫ → 0 < Minimality.det3 s n u → IsLocallyRupert V := by
    rintro s u hsn hun hsu ⟨s1, s2, s3⟩ ⟨u1, u2, u3⟩ hd
    have ps : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at s1)
    have pu : 0 < ‖u‖ := norm_pos_iff.2 (by rintro rfl; simp at u1)
    have ps' := inv_pos.2 ps
    have pu' := inv_pos.2 pu
    obtain ⟨R, hR, hRw⟩ := exists_SO3 (a := ‖s‖⁻¹ • s) (b := n) (c := ‖u‖⁻¹ • u)
      (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp) hn
      (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp)
      (by rw [real_inner_smul_left, hsn, mul_zero])
      (by rw [real_inner_smul_left, real_inner_smul_right, hsu]; ring)
      (by rw [real_inner_smul_right, real_inner_comm, hun, mul_zero])
      (by
        have : Minimality.det3 (‖s‖⁻¹ • s) n (‖u‖⁻¹ • u) = ‖s‖⁻¹ * ‖u‖⁻¹ * Minimality.det3 s n u := by
          simp only [Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; positivity)
    refine isLocallyRupert_of_isLocallyRupert_image_rotation R hR V ?_
    have im : ∀ y : ℝ³, y ∈ V.image R.toEuclideanLin ↔ ∃ z ∈ V, R.toEuclideanLin z = y := fun y => Finset.mem_image
    have hR0 : ∀ z y : ℝ, ∀ w : ℝ³, ⟪n, w⟫ = 0 → R.toEuclideanLin (y • w + z • n) =
        !₂[y * (‖s‖⁻¹ * ⟪s, w⟫), z, y * (‖u‖⁻¹ * ⟪u, w⟫)] := by
      intro z y w hw
      rw [hRw]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hsn, hun, hn, hw]
      ext i; fin_cases i <;> simp
    have m : ∀ z y : ℝ, ∀ w : ℝ³, ⟪n, w⟫ = 0 → y • w + z • n ∈ V →
        !₂[y * (‖s‖⁻¹ * ⟪s, w⟫), z, y * (‖u‖⁻¹ * ⟪u, w⟫)] ∈ V.image R.toEuclideanLin := fun z y w hw hm =>
      (im _).2 ⟨_, hm, hR0 z y w hw⟩
    have hneg : ∀ a b : ℝ, -(!₂[a, 0, b] : ℝ³) = !₂[-a, 0, -b] := fun a b => by
      ext i; fin_cases i <;> simp
    refine isLocallyRupert_of_spin _ (h := h) (c₀ := ‖s‖⁻¹ * ⟪s, c⟫) (c₂ := ‖u‖⁻¹ * ⟪u, c⟫) (hz.trans hzh)
      (mul_pos ps' s1) (mul_pos pu' u1) ?_ ?_ ?_ ?_
    · have := m h 0 c hc (by rw [hV]; simp)
      simpa using this
    · have := m 0 1 c hc (by rw [hV]; simp)
      simpa using this
    · have := m 0 (-1) c hc (by rw [hV]; simp)
      rw [hneg]
      simpa using this
    · intro w hw
      obtain ⟨z, hz', rfl⟩ := (im w).1 hw
      rw [hV] at hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      have g : ∀ z y : ℝ, y = 1 ∨ y = -1 → ∀ w : ℝ³, ⟪n, w⟫ = 0 → 0 < ⟪s, w⟫ → 0 < ⟪u, w⟫ → 0 < z → z < h →
          0 < (R.toEuclideanLin (y • w + z • n)) 1 ∧ (R.toEuclideanLin (y • w + z • n)) 1 < h ∧
            0 < (R.toEuclideanLin (y • w + z • n)) 0 * (R.toEuclideanLin (y • w + z • n)) 2 := by
        intro z y hy w hw h1 h2 h3 h4
        rw [hR0 z y w hw]
        refine ⟨by simpa using h3, by simpa using h4, ?_⟩
        have : 0 < (‖s‖⁻¹ * ⟪s, w⟫) * (‖u‖⁻¹ * ⟪u, w⟫) := by positivity
        rcases hy with rfl | rfl <;> simpa using this
      rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left
        have := hR0 h 0 c hc
        simpa using this
      · right; left
        have := hR0 0 1 z hc
        simpa using this
      · right; right; left
        have := hR0 0 (-1) c hc
        rw [hneg]
        simpa using this
      · have := g zp 1 (Or.inl rfl) p hp s2 u2 hz hzh
        rw [one_smul] at this; exact Or.inr (Or.inr (Or.inr this))
      · have := g zp (-1) (Or.inr rfl) p hp s2 u2 hz hzh
        rw [neg_one_smul] at this; exact Or.inr (Or.inr (Or.inr this))
      · have := g zq 1 (Or.inl rfl) q hq s3 u3 hzq hqh
        rw [one_smul] at this; exact Or.inr (Or.inr (Or.inr this))
      · have := g zq (-1) (Or.inr rfl) q hq s3 u3 hzq hqh
        rw [neg_one_smul] at this; exact Or.inr (Or.inr (Or.inr this))
  obtain ⟨s, u, h1, h2, h3, h4, h5⟩ := exists_quadrant hn hc hp hq hcp hcq hpq
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hs0 : s ≠ 0 := by rintro rfl; simp at h4
  have hu0 : u ≠ 0 := by rintro rfl; simp at h5
  have hd : Minimality.det3 s n u ≠ 0 :=
    ThirdTurn.det3_ne_zero hs0 hn0 hu0 h1 h3 (by rw [real_inner_comm]; exact h2)
  rcases lt_or_gt_of_ne hd with hd | hd
  · refine main u s h2 h1 (by rw [real_inner_comm]; exact h3) h5 h4 ?_
    have : Minimality.det3 u n s = -Minimality.det3 s n u := by simp only [Minimality.det3_expand]; ring
    rw [this]; linarith
  · exact main s u h1 h2 h3 h4 h5 hd

end MinimalityExtra.HalfTurn
