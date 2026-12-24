module

public import MinimalityExtra
public import Minimality.Tilt
public import Minimality.BadViews

/-!
# A solid with a hinge is locally Rupert

Look at the solid along `u` and turn it a little about a line (the hinge). Suppose that every vertex on the
outline that is not on the hinge moves strictly into the shadow. Then the solid is locally Rupert
(`hingeIsLocallyRupert`).

Only the points on the hinge need an argument, since the turn does not move them. Take the hinge through the
origin, with direction `a`, and let `P` be the projection. After the turn by a small angle `s`, tilt the solid
about the horizontal axis perpendicular to `a`, by an angle of size `s ^ 2`. The tilt changes `P a` to
`(1 - κ) • P a` (`proj_tilt`). For a tilt in the right sense `κ > 0`: If the hinge is not horizontal, the tilt
makes it steeper; if it is horizontal, its shadow gets shorter in both senses, to second order. Finally move the
copy by `κ • g`, where `g` is a point in the interior of the shadow. A point `x` of the hinge gets the shadow
`(1 - κ) • P x + κ • g`, which is in the interior. The tilt and the shift have the derivative `0` at `s = 0`,
so the velocities of the other points do not change.

A horizontal hinge can have no strictly inward first-order motion at the view `u`, so the proof does not go
through `HasInwardMotion`.
-/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Minimality.Hinge

/-! ## Rotation curves -/

theorem rotCurve_zero' (ω : ℝ³) : rotCurve ω 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotCurve, cayley, cayleyDen]

theorem rotCurve_mem (ω : ℝ³) (s : ℝ) : rotCurve ω s ∈ SO3 := by
  have hd : (1 + (s / 2 * ω 0) ^ 2 + (s / 2 * ω 1) ^ 2 + (s / 2 * ω 2) ^ 2) ≠ 0 := by positivity
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCurve, cayley, cayleyDen, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · simp [rotCurve, cayley, cayleyDen, Matrix.det_fin_three]
    field_simp
    ring

/-- The entries of a rational rotation curve have the derivative `[ω]×` at `0`. -/
theorem hasDerivAt_rotCurve' (ω : ℝ³) (i j : Fin 3) :
    HasDerivAt (fun s => rotCurve ω s i j) (crossMatrix ω i j) 0 := by
  have aux : ∀ a b c q : ℝ, HasDerivAt (fun s : ℝ => c + (s * a + s ^ 2 * b) / (1 + s ^ 2 * q)) a 0 := by
    intro a b c q
    have h1 : HasDerivAt (fun s : ℝ => s * a + s ^ 2 * b) (1 * a + (2 * (0:ℝ) ^ 1 * 1) * b) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const a).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const b)
    have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * q) ((2 * (0:ℝ) ^ 1 * 1) * q) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const q).const_add 1
    exact ((h1.div h2 (by simp)).const_add c).congr_deriv (by simp)
  have hfun : (fun s => rotCurve ω s i j) = fun s : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      (s * crossMatrix ω i j + s ^ 2 * ((crossMatrix ω * crossMatrix ω) i j / 2)) /
        (1 + s ^ 2 * ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)) := by
    funext s
    have hd : (1 + s ^ 2 * ((ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)) ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [rotCurve, cayley, cayleyDen, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  rw [hfun]
  exact aux _ _ _ _

/-- A rotation fixes its axis. -/
theorem rotCurve_axis (a : ℝ³) (s : ℝ) : (rotCurve a s).toEuclideanLin a = a := by
  have hd : (1 + (s / 2 * a 0) ^ 2 + (s / 2 * a 1) ^ 2 + (s / 2 * a 2) ^ 2) ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [rotCurve, cayley, cayleyDen, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three] <;> field_simp <;> ring

/-- The horizontal axis perpendicular to `a`, with a factor `c` for the sense of the rotation. -/
noncomputable def tiltAxis (c : ℝ) (a : ℝ³) : ℝ³ := !₂[c * a 1, -(c * a 0), 0]

/-- The factor by which the tilt by `s ^ 2` shortens the shadow of the hinge is `1 - shrink c a s`. -/
noncomputable def shrink (c : ℝ) (a : ℝ³) (s : ℝ) : ℝ :=
  (s ^ 2 * (c * a 2) + s ^ 4 * (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 2)) /
    (1 + s ^ 4 * (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 4))

theorem proj_tilt (c : ℝ) (a : ℝ³) (s : ℝ) :
    proj_xy ((rotCurve (tiltAxis c a) (s ^ 2)).toEuclideanLin a) = (1 - shrink c a s) • proj_xy a := by
  have hd : (1 + s ^ 4 * (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 4)) ≠ 0 := by positivity
  have hd' : (1 + (s ^ 2 / 2 * (c * a 1)) ^ 2 + (s ^ 2 / 2 * (c * a 0)) ^ 2) =
      (1 + s ^ 4 * (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 4)) := by ring
  ext i
  fin_cases i <;>
    simp [rotCurve, cayley, cayleyDen, tiltAxis, shrink, proj_xy, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three, hd'] <;> field_simp <;> ring

theorem shrink_zero (c : ℝ) (a : ℝ³) : shrink c a 0 = 0 := by simp [shrink]

theorem hasDerivAt_shrink (c : ℝ) (a : ℝ³) : HasDerivAt (shrink c a) 0 0 := by
  have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c * a 2)).add
    ((hasDerivAt_pow 4 (0 : ℝ)).mul_const (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 2))
  have h2 := ((hasDerivAt_pow 4 (0 : ℝ)).mul_const (c ^ 2 * (a 0 ^ 2 + a 1 ^ 2) / 4)).const_add 1
  exact (h1.div h2 (by simp)).congr_deriv (by simp)

/-- For a tilt in the right sense the shadow of the hinge gets shorter. -/
theorem shrink_pos {c : ℝ} {a : ℝ³} (hc : c ≠ 0) (hca : 0 ≤ c * a 2) (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    0 < shrink c a s := by
  refine div_pos ?_ (by positivity)
  by_cases h : a 0 ^ 2 + a 1 ^ 2 = 0
  · have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h2 : a 2 ≠ 0 := fun h2 => ha (by ext i; fin_cases i <;> simp [h0, h1, h2])
    have := lt_of_le_of_ne hca (mul_ne_zero hc h2).symm
    rw [h]; positivity
  · have : 0 < a 0 ^ 2 + a 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    positivity

/-- The turn about the hinge, followed by the tilt. -/
noncomputable def turn (c : ℝ) (a : ℝ³) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotCurve (tiltAxis c a) (s ^ 2) * rotCurve a s

theorem turn_zero (c : ℝ) (a : ℝ³) : turn c a 0 = 1 := by simp [turn, rotCurve_zero']

theorem hasDerivAt_turn (c : ℝ) (a : ℝ³) (i j : Fin 3) :
    HasDerivAt (fun s => turn c a s i j) (crossMatrix a i j) 0 := by
  have hT : ∀ k, HasDerivAt (fun s : ℝ => rotCurve (tiltAxis c a) (s ^ 2) i k) 0 0 := fun k => by
    have h1 : HasDerivAt (fun s => rotCurve (tiltAxis c a) s i k) (crossMatrix (tiltAxis c a) i k)
        ((0 : ℝ) ^ 2) := by simpa using hasDerivAt_rotCurve' (tiltAxis c a) i k
    exact (HasDerivAt.comp (h := fun s : ℝ => s ^ 2) (0 : ℝ) h1 (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv
      (by simp)
  have h := (((hT 0).mul (hasDerivAt_rotCurve' a 0 j)).add ((hT 1).mul (hasDerivAt_rotCurve' a 1 j))).add
    ((hT 2).mul (hasDerivAt_rotCurve' a 2 j))
  have hfun : (fun s => turn c a s i j) = fun s => rotCurve (tiltAxis c a) (s ^ 2) i 0 * rotCurve a s 0 j +
      rotCurve (tiltAxis c a) (s ^ 2) i 1 * rotCurve a s 1 j +
      rotCurve (tiltAxis c a) (s ^ 2) i 2 * rotCurve a s 2 j := by
    funext s; rw [turn, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hfun]
  refine h.congr_deriv ?_
  fin_cases i <;> simp [rotCurve_zero']

/-- The turn and the tilt move the shadow of a point on the hinge towards the origin. -/
theorem proj_turn_axis (c : ℝ) (a : ℝ³) (s l : ℝ) :
    proj_xy ((turn c a s).toEuclideanLin (l • a)) = (1 - shrink c a s) • proj_xy (l • a) := by
  have h : (turn c a s).toEuclideanLin a =
      (rotCurve (tiltAxis c a) (s ^ 2)).toEuclideanLin ((rotCurve a s).toEuclideanLin a) := by
    simp [turn, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [map_smul, h, rotCurve_axis, Noperts.Pipeline.proj_xy_smul, proj_tilt, Noperts.Pipeline.proj_xy_smul,
    smul_comm]

/-- The screen velocity of a point. -/
theorem hasDerivAt_proj (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) (A i j) 0) (v : ℝ³) :
    HasDerivAt (fun s => proj_xy ((R s).toEuclideanLin v)) (proj_xy (A.toEuclideanLin v)) 0 := by
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => R s k 0 * v 0 + R s k 1 * v 1 + R s k 2 * v 2)
      (A k 0 * v 0 + A k 1 * v 1 + A k 2 * v 2) 0 := fun k =>
    (((hR k 0).mul_const _).add ((hR k 1).mul_const _)).add ((hR k 2).mul_const _)
  have h := ((hk 0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hk 1).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have e : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, proj_xy (M.toEuclideanLin v) =
      (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro M
    ext i
    fin_cases i <;> simp [proj_xy, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  simp only [e]
  exact h

/-! ## The passage -/

/-- The case of a hinge through the origin and the view along `ez`. -/
theorem isLocallyRupert_of_hinge_ez (V : Finset ℝ³) {a : ℝ³} (ha : a ≠ 0)
    (hint : (interior (proj_xy '' convexHull ℝ (V : Set ℝ³))).Nonempty)
    (h : ∀ v ∈ V, cross a v = 0 ∨
      IsInwardAt (proj_xy '' convexHull ℝ (V : Set ℝ³)) (proj_xy v) (proj_xy (cross a v))) :
    IsLocallyRupert V := by
  classical
  set S := proj_xy '' convexHull ℝ (V : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hmem : ∀ v ∈ V, proj_xy v ∈ closure S := fun v hv =>
    subset_closure ⟨v, subset_convexHull ℝ _ hv, rfl⟩
  obtain ⟨g, hg⟩ := hint
  obtain ⟨c, hc, hca⟩ : ∃ c : ℝ, c ≠ 0 ∧ 0 ≤ c * a 2 := by
    rcases le_total 0 (a 2) with h | h
    · exact ⟨1, one_ne_zero, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  -- the points off the hinge
  have hoff := eventually_forall_mem_interior (V.filter fun v => cross a v ≠ 0) hSc
    (fun v s => shrink c a s • g + proj_xy ((turn c a s).toEuclideanLin v)) (fun v => proj_xy (cross a v))
    (fun v hv => by simpa [shrink_zero, turn_zero] using hmem v (Finset.mem_filter.1 hv).1)
    (fun v _ => by
      have := ((hasDerivAt_shrink c a).smul_const g).add (hasDerivAt_proj _ _ (hasDerivAt_turn c a) v)
      rw [crossMatrix_apply, zero_smul, zero_add] at this
      exact this.hasDerivWithinAt)
    (fun v hv => by
      have hv := Finset.mem_filter.1 hv
      simpa [shrink_zero, turn_zero] using (h v hv.1).resolve_left hv.2)
  have hκ : Tendsto (shrink c a) (𝓝[>] 0) (𝓝 0) := by
    have := (hasDerivAt_shrink c a).continuousAt.tendsto
    rw [shrink_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  intro ε hε
  have hclose : ∀ i j, ∀ᶠ s in 𝓝[>] (0 : ℝ), |(turn c a s - 1) i j| < ε := fun i j => by
    have h1 := ((hasDerivAt_turn c a i j).continuousAt.tendsto.sub_const
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).abs
    simp only [turn_zero, sub_self, abs_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  have hoffset : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖shrink c a s • g‖ < ε := by
    have h1 := (hκ.smul_const g).norm
    rw [zero_smul, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds hε)
  obtain ⟨s, ⟨⟨⟨hs, hoff⟩, hclose⟩, hoffset⟩, hκ1⟩ := ((((eventually_mem_nhdsWithin.and hoff).and
    (eventually_all.2 fun i => eventually_all.2 (hclose i))).and hoffset).and
    (hκ.eventually (gt_mem_nhds one_pos))).exists
  have hκ0 := shrink_pos hc hca ha hs
  have key : ∀ v ∈ V, shrink c a s • g + proj_xy ((turn c a s).toEuclideanLin v) ∈ interior S := by
    intro v hv
    by_cases hv0 : cross a v = 0
    · have e := eq_smul_of_cross_eq_zero ha hv0
      have hin := hSc.combo_interior_closure_mem_interior hg (hmem v hv) hκ0 (sub_nonneg.2 hκ1.le)
        (add_sub_cancel _ _)
      rw [e] at hin ⊢
      rwa [proj_turn_axis]
    · exact hoff v (Finset.mem_filter.2 ⟨hv, hv0⟩)
  refine ⟨turn c a s, Submonoid.mul_mem _ (rotCurve_mem _ _) (rotCurve_mem _ _), shrink c a s • g, 1,
    Submonoid.one_mem _, hclose, hoffset, ?_⟩
  have hout : {x | ∃ p ∈ convexHull ℝ (V : Set ℝ³),
      proj_xy ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin p) = x} = S := by
    simp [hS, Set.image]
  dsimp only
  rw [hout]
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (shrink c a s • g)).toAffineMap.comp
    (projL ∘ₗ (turn c a s).toEuclideanLin).toAffineMap
  have hf : ∀ p, f p = shrink c a s • g + proj_xy ((turn c a s).toEuclideanLin p) := fun p => by
    simp [f, projL_apply, vadd_eq_add]
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ f ⁻¹' interior S :=
    convexHull_min (fun v hv => by rw [Set.mem_preimage, hf]; exact key v hv)
      (hSc.interior.affine_preimage f)
  rintro _ ⟨p, hp, rfl⟩
  have := hsub hp
  rwa [Set.mem_preimage, hf] at this

/-- A convex set in the plane without interior points is orthogonal to some direction. -/
theorem exists_normal_of_interior_empty {S : Set ℝ²} (hS : Convex ℝ S) (hne : S.Nonempty)
    (h : ¬ (interior S).Nonempty) : ∃ n : ℝ², n ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ⟪n, x - y⟫ = 0 := by
  have h1 : affineSpan ℝ S ≠ ⊤ := fun h1 => h (hS.interior_nonempty_iff_affineSpan_eq_top.2 h1)
  have h2 : (affineSpan ℝ S).direction ≠ ⊤ := fun h2 =>
    h1 ((AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ S))).1 h2)
  have h3 : (affineSpan ℝ S).directionᗮ ≠ ⊥ := fun h3 => h2 ((Submodule.orthogonal_eq_bot_iff).1 h3)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨n, hn0, fun x hx y hy => ?_⟩
  have := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) (mem_affineSpan ℝ hy)
  exact Submodule.inner_left_of_mem_orthogonal this hn

/-- **A solid with a hinge is locally Rupert.** -/
theorem isLocallyRupert_of_hinge (V : Finset ℝ³) {u p a : ℝ³} (hu : u ≠ 0)
    (hoff : ∃ v ∈ V, cross a (v - p) ≠ 0)
    (h : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      cross a (v - p) = 0 ∨ ⟪m, cross a (v - p)⟫ < 0) :
    IsLocallyRupert V := by
  classical
  obtain ⟨v₀, hv₀, h₀⟩ := hoff
  have ha : a ≠ 0 := by rintro rfl; exact h₀ (by ext i; fin_cases i <;> simp [cross])
  obtain ⟨Q, hQ, r, hr, hQu⟩ := exists_rotation_to_ez_pos u hu
  refine isLocallyRupert_of_isLocallyRupert_image_add (-p) V
    (isLocallyRupert_of_isLocallyRupert_image_rotation Q hQ _ ?_)
  set W := (V.image fun x => -p + x).image Q.toEuclideanLin with hW
  have hWmem : ∀ {x : ℝ³}, x ∈ W ↔ ∃ v ∈ V, Q.toEuclideanLin (v - p) = x := by
    intro x; simp [hW, Finset.mem_image, neg_add_eq_sub]
  set S := proj_xy '' convexHull ℝ (W : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hmem : ∀ v ∈ V, proj_xy (Q.toEuclideanLin (v - p)) ∈ S := fun v hv =>
    ⟨_, subset_convexHull ℝ _ (hWmem.2 ⟨v, hv, rfl⟩), rfl⟩
  -- the condition of the theorem, on the screen
  have hscreen : ∀ v ∈ V, ∀ n : ℝ², n ≠ 0 →
      (∀ q ∈ S, ⟪n, q - proj_xy (Q.toEuclideanLin (v - p))⟫ ≤ 0) →
      cross a (v - p) = 0 ∨ ⟪n, proj_xy (Q.toEuclideanLin (cross a (v - p)))⟫ < 0 := by
    intro v hv n hn hext
    set N : ℝ³ := !₂[n 0, n 1, 0] with hN
    have hNp : ∀ x : ℝ³, ⟪N, x⟫ = ⟪n, proj_xy x⟫ := fun x => by
      simp [hN, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, proj_xy]
    have hm : ∀ x : ℝ³, ⟪(so3Isometry hQ).symm N, x⟫ = ⟪n, proj_xy (Q.toEuclideanLin x)⟫ := fun x => by
      rw [← hNp, ← (so3Isometry hQ).inner_map_map, LinearIsometryEquiv.apply_symm_apply, so3Isometry_apply]
    have hN0 : N ≠ 0 := fun h0 => hn (by
      ext i
      fin_cases i
      · simpa [hN] using congrArg (fun z : ℝ³ => z 0) h0
      · simpa [hN] using congrArg (fun z : ℝ³ => z 1) h0)
    rw [← hm]
    refine h _ (by simpa using hN0) ?_ v hv fun w hw => ?_
    · rw [hm, hQu, ← hNp]; simp [hN, ez, PiLp.inner_apply]
    · have := hext _ (hmem w hw)
      rw [proj_rot_sub, ← hm, sub_sub_sub_cancel_right, inner_sub_right] at this
      linarith
  have hint : (interior S).Nonempty := by
    by_contra hne
    obtain ⟨n, hn, hflat⟩ := exists_normal_of_interior_empty hSc ⟨_, hmem v₀ hv₀⟩ hne
    have h1 := (hscreen v₀ hv₀ n hn fun q hq => (hflat q hq _ (hmem v₀ hv₀)).le).resolve_left h₀
    have h2 := (hscreen v₀ hv₀ (-n) (neg_ne_zero.2 hn) fun q hq => by
      rw [inner_neg_left, hflat q hq _ (hmem v₀ hv₀), neg_zero]).resolve_left h₀
    rw [inner_neg_left] at h2
    linarith
  refine isLocallyRupert_of_hinge_ez W (a := Q.toEuclideanLin a) ?_ hint fun x hx => ?_
  · intro h0
    exact ha ((so3Isometry hQ).injective (by rw [so3Isometry_apply, h0, map_zero]))
  · obtain ⟨v, hv, rfl⟩ := hWmem.1 hx
    rw [← cross_toEuclideanLin hQ]
    by_cases hv0 : cross a (v - p) = 0
    · exact Or.inl (by rw [hv0, map_zero])
    · exact Or.inr (isInwardAt_of_forall_normal hSc hint (subset_closure (hmem v hv)) _
        fun n hn hext => (hscreen v hv n hn hext).resolve_left hv0)

end Minimality.Hinge

namespace MinimalityExtra

theorem hingeIsLocallyRupert : HingeIsLocallyRupert := fun V _ _ _ hu hoff h =>
  Minimality.Hinge.isLocallyRupert_of_hinge V hu hoff h

/-- A solid with a hinge is not rigid to first order: The turn about the hinge moves no extreme vertex outward. -/
theorem not_rigidToFirstOrder_of_hinge {n : ℕ} (v : Fin n → ℝ³) {u p a : ℝ³} (hu : u ≠ 0)
    (hoff : ∃ i, cross a (v i - p) ≠ 0)
    (h : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) →
      cross a (v i - p) = 0 ∨ ⟪m, cross a (v i - p)⟫ < 0) :
    ¬ RigidToFirstOrder v := by
  intro hr
  obtain ⟨i₀, h₀⟩ := hoff
  have ha : a ≠ 0 := by rintro rfl; exact h₀ (by ext i; fin_cases i <;> simp [cross])
  obtain ⟨m, hmu, H⟩ := hr u a (-cross a p) hu ha
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪m, v j⟫
  have h1 := H i hi
  have e : cross a (v i) + -cross a p = cross a (v i - p) := by
    ext k; fin_cases k <;> simp [cross] <;> ring
  rw [e] at h1
  have hm : m ≠ 0 := by rintro rfl; simp at h1
  rcases h m hm hmu i hi with h2 | h2
  · rw [h2, inner_zero_right] at h1; exact h1.false
  · exact h1.not_gt h2

end MinimalityExtra

end
