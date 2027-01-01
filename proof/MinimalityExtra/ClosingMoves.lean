module

public import MinimalityExtra.SingularFlex
public import MinimalityExtra.Hinge
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Moves of the vertices that close the contacts of a nopert

Move the vertices `v i` of a nopert with the velocities `d i`. If solids `v + t d` with small `t > 0` have passages, these
tend to a fit of `v`. Here the limits are treated whose two copies are turned differently.

At such a fit look at a contact: a screen direction `m`, a vertex `i` of the inner copy and a vertex `j` of the outer copy
that are both extreme in the direction `m`. The move opens this contact with the speed `⟪m, R (d j) - A (d i)⟫`, where
`A` and `R` are the two rotations. If the inner copy gains at all contacts, the solids `v + t d` have no passage near this
fit. Three changes of the velocities are free: a rigid motion of each copy, one for all contacts of the fit, and a turn `s`
of the direction `m`, one for each contact. The turn is needed when a vertex touches a side from inside: without it, the
condition would ask for a gain at both ends of the side.

The proof compares the same pose of both solids, up to the free motions, so there is no remainder to estimate.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- **The velocities `d` close the fit `(Ri, o, Ro)`.** There are rigid velocity fields `x ↦ ω × x` and `x ↦ ω' × x` and
a shift `a` such that for each direction `m`, with some turn `s` of it, the inner copy gains at each contact `(i, j)`. -/
def ClosesFit {n : ℕ} (v d : Fin n → ℝ³) (Ri : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (Ro : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (ω ω' : ℝ³) (a : EuclideanSpace ℝ (Fin 2)), ∀ m : EuclideanSpace ℝ (Fin 2), m ≠ 0 →
    ∃ s : EuclideanSpace ℝ (Fin 2), ∀ i j,
      (∀ k, ⟪m, proj_xy (Ro.toEuclideanLin (v k))⟫ ≤ ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫) →
      ⟪m, o + proj_xy (Ri.toEuclideanLin (v i))⟫ = ⟪m, proj_xy (Ro.toEuclideanLin (v j))⟫ →
      0 < ⟪m, a + proj_xy (Ri.toEuclideanLin (d i + cross ω (v i))) - proj_xy (Ro.toEuclideanLin (d j + cross ω' (v j)))⟫ +
        ⟪s, o + proj_xy (Ri.toEuclideanLin (v i)) - proj_xy (Ro.toEuclideanLin (v j))⟫

/-- **A closing move keeps a nopert.** Let `v` be a nopert that is rigid to first order at every view, and let the
velocities `d` close each fit whose two copies are turned differently. Then `v + t d` is a nopert for all small `t > 0`. -/
def ClosingMoveKeepsNopert : Prop :=
  ∀ (n : ℕ) (v d : Fin n → ℝ³), SpansNopert v → RigidToFirstOrder v →
    (∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ o, ShadowFits v Ri o Ro → Ri ≠ Ro → ClosesFit v d Ri o Ro) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, SpansNopert fun i => v i + t • d i

end MinimalityExtra

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {n : ℕ}

/-- The rotations `rotCurve ω (-t)` move `x` with the velocity `-ω × x`. -/
theorem tendsto_turn_back (ω x : ℝ³) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) (lt : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k => (t k)⁻¹ • (x - (rotCurve ω (-t k)).toEuclideanLin x)) atTop (𝓝 (MinimalityExtra.cross ω x)) := by
  have ln : Tendsto (fun k => -t k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using lt.neg, Eventually.of_forall fun k => by simpa using (ht k).ne'⟩
  have l1 : Tendsto (fun k => (t k)⁻¹ • ((1 : M₃) - rotCurve ω (-t k))) atTop (𝓝 (crossMatrix ω)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := ((Hinge.hasDerivAt_rotCurve' ω i j).tendsto_slope_zero).comp ln
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, zero_add, Hinge.rotCurve_zero', smul_eq_mul, Matrix.smul_apply, Matrix.sub_apply]
    rw [inv_neg]; ring
  have l2 := tendsto_tel l1 (tendsto_const_nhds (x := x))
  have e : (crossMatrix ω).toEuclideanLin x = MinimalityExtra.cross ω x := by
    ext i; fin_cases i <;> simp [crossMatrix, MinimalityExtra.cross, tel_apply] <;> ring
  rw [e] at l2
  refine l2.congr fun k => ?_
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply]
  simp

/-- A nopert has no passage at the turned pose `(M E, M' E')`, so some unit direction is bad. -/
theorem exists_bad_direction {v : Fin n → ℝ³} (hv : SpansNopert v) {M M' E E' : M₃} (hM : M ∈ SO3) (hM' : M' ∈ SO3)
    (hE : E ∈ SO3) (hE' : E' ∈ SO3) (o : ℝ²) : ∃ m : ℝ², ‖m‖ = 1 ∧ ∃ i, ∀ j, ⟪m, sh M' (E'.toEuclideanLin (v j))⟫ ≤
      ⟪m, o + sh M (E.toEuclideanLin (v i))⟫ := by
  have h := not_pass_of_nopert hv (o := o) (mul_mem hM hE) (mul_mem hM' hE')
  simp only [Pass] at h
  push Not at h
  obtain ⟨m, hm, i, hi⟩ := h
  refine ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)], i, fun j => ?_⟩
  have := hi j
  rw [sh_mul, sh_mul] at this
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem smul_sh_quotient {T : ℝ} (hT : T ≠ 0) (M : M₃) (x y z : ℝ³) :
    T • sh M (y + T⁻¹ • (x - z)) = sh M (x + T • y) - sh M z := by
  rw [sh_eq, sh_eq, sh_eq]
  ext i; fin_cases i <;> simp <;> field_simp <;> ring

/-- No passages of `v + t d` near a fit that `d` closes. -/
theorem no_limit_of_closesFit {v d : Fin n → ℝ³} (hv : SpansNopert v) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k)
    (lt : Tendsto t atTop (𝓝 0)) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (hp : ∀ k, Pass (fun i => v i + t k • d i) (Ri k) (o k) (Ro k)) {A R : M₃} {o₀ : ℝ²}
    (lA : Tendsto Ri atTop (𝓝 A)) (lR : Tendsto Ro atTop (𝓝 R)) (lo : Tendsto o atTop (𝓝 o₀))
    (hc : ClosesFit v d A o₀ R) : False := by
  obtain ⟨ω, ω', a, H⟩ := hc
  -- the turned poses of the old solid
  obtain ⟨E, hE⟩ : ∃ E : ℕ → M₃, E = fun k => rotCurve ω (-t k) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : ℕ → M₃, E' = fun k => rotCurve ω' (-t k) := ⟨_, rfl⟩
  have lE : ∀ x, Tendsto (fun k => (t k)⁻¹ • (x - (E k).toEuclideanLin x)) atTop (𝓝 (MinimalityExtra.cross ω x)) := by
    rw [hE]; exact fun x => tendsto_turn_back ω x ht lt
  have lE' : ∀ x, Tendsto (fun k => (t k)⁻¹ • (x - (E' k).toEuclideanLin x)) atTop (𝓝 (MinimalityExtra.cross ω' x)) := by
    rw [hE']; exact fun x => tendsto_turn_back ω' x ht lt
  have lim1 : ∀ {E : ℕ → M₃} {ω : ℝ³}, (∀ x, Tendsto (fun k => (t k)⁻¹ • (x - (E k).toEuclideanLin x)) atTop
      (𝓝 (MinimalityExtra.cross ω x))) → ∀ x, Tendsto (fun k => (E k).toEuclideanLin x) atTop (𝓝 x) := by
    intro E ω h x
    have := (tendsto_const_nhds (x := x)).sub (lt.smul (h x))
    rw [zero_smul, sub_zero] at this
    refine this.congr fun k => ?_
    rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul, sub_sub_cancel]
  -- the old solid has no passage there, so some direction is bad
  have bad : ∀ k, ∃ m : ℝ², ‖m‖ = 1 ∧ ∃ i, ∀ j, ⟪m, sh (Ro k) ((E' k).toEuclideanLin (v j))⟫ ≤
      ⟪m, (o k - t k • a) + sh (Ri k) ((E k).toEuclideanLin (v i))⟫ := fun k =>
    exists_bad_direction hv (hRi k) (hRo k) (by rw [hE]; exact Hinge.rotCurve_mem ω (-t k))
      (by rw [hE']; exact Hinge.rotCurve_mem ω' (-t k)) _
  choose m hm i hi using bad
  obtain ⟨i₀, φ, hφ, hiφ⟩ := exists_const_subseq i
  obtain ⟨m₀, hm₀, ψ, hψ, lm⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq (x := fun k => m (φ k)) (fun k => by simp [hm])
  have hm0 : m₀ ≠ 0 := by rintro rfl; simp at hm₀
  obtain ⟨s, hs⟩ := H m₀ hm0
  have t1 := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  -- the passage at the turned direction
  have lm' : Tendsto (fun k => m (φ (ψ k)) + t (φ (ψ k)) • s) atTop (𝓝 m₀) := by
    simpa using Tendsto.add lm ((lt.comp t1).smul_const s)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lm'.eventually_ne hm0)
  have good : ∀ k, ∃ j, ⟪m (φ (ψ (k + N))) + t (φ (ψ (k + N))) • s, o (φ (ψ (k + N))) + sh (Ri (φ (ψ (k + N)))) (v i₀ + t (φ (ψ (k + N))) • d i₀)⟫ <
      ⟪m (φ (ψ (k + N))) + t (φ (ψ (k + N))) • s, sh (Ro (φ (ψ (k + N)))) (v j + t (φ (ψ (k + N))) • d j)⟫ := fun k =>
    hp _ _ (hN _ (Nat.le_add_left _ _)) i₀
  choose j hj using good
  obtain ⟨j₀, χ, hχ, hjχ⟩ := exists_const_subseq j
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, κ = fun k => φ (ψ (χ k + N)) := ⟨_, rfl⟩
  have lχ : Tendsto (fun k => χ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hχ.tendsto_atTop
  have lκ : Tendsto κ atTop atTop := by rw [hκ]; exact t1.comp lχ
  have Lm : Tendsto (fun k => m (κ k)) atTop (𝓝 m₀) := by
    rw [hκ]; exact Tendsto.comp (g := fun k => m (φ (ψ k))) lm lχ
  have LA := lA.comp lκ
  have LR := lR.comp lκ
  have Lo := lo.comp lκ
  have Lt := lt.comp lκ
  have h1 : ∀ k j, ⟪m (κ k), sh (Ro (κ k)) ((E' (κ k)).toEuclideanLin (v j))⟫ ≤
      ⟪m (κ k), (o (κ k) - t (κ k) • a) + sh (Ri (κ k)) ((E (κ k)).toEuclideanLin (v i₀))⟫ := by
    intro k j
    have := hi (κ k) j
    have e : i (κ k) = i₀ := by rw [hκ]; exact hiφ _
    rwa [e] at this
  have h2 : ∀ k, ⟪m (κ k) + t (κ k) • s, o (κ k) + sh (Ri (κ k)) (v i₀ + t (κ k) • d i₀)⟫ <
      ⟪m (κ k) + t (κ k) • s, sh (Ro (κ k)) (v j₀ + t (κ k) • d j₀)⟫ := by
    intro k
    have := hj (χ k)
    rw [hjχ] at this
    rw [hκ]; exact this
  have LEi := tendsto_sh LA ((lim1 lE (v i₀)).comp lκ)
  have LEo := fun j => tendsto_sh LR ((lim1 lE' (v j)).comp lκ)
  have Lta : Tendsto (fun k => o (κ k) - t (κ k) • a) atTop (𝓝 o₀) := by simpa using Tendsto.sub Lo (Lt.smul_const a)
  -- the limit direction is a contact
  have c1 : ∀ j, ⟪m₀, sh R (v j)⟫ ≤ ⟪m₀, o₀ + sh A (v i₀)⟫ := fun j =>
    le_of_tendsto_of_tendsto' (Lm.inner (LEo j)) (Lm.inner (Lta.add LEi)) fun k => h1 k j
  have Lv : ∀ x y : ℝ³, Tendsto (fun k => x + t (κ k) • y) atTop (𝓝 x) := fun x y => by
    simpa using (tendsto_const_nhds (x := x)).add (Lt.smul_const y)
  have Lms : Tendsto (fun k => m (κ k) + t (κ k) • s) atTop (𝓝 m₀) := by simpa using Lm.add (Lt.smul_const s)
  have c2 : ⟪m₀, o₀ + sh A (v i₀)⟫ ≤ ⟪m₀, sh R (v j₀)⟫ :=
    le_of_tendsto_of_tendsto' (Lms.inner (Lo.add (tendsto_sh LA (Lv _ _)))) (Lms.inner (tendsto_sh LR (Lv _ _))) fun k => (h2 k).le
  have hpos := hs i₀ j₀ c1 (le_antisymm c2 (c1 j₀))
  -- divide the difference of the two inequalities by `t`
  have L1 := tendsto_sh LA ((tendsto_const_nhds (x := d i₀)).add ((lE (v i₀)).comp lκ))
  have L2 := tendsto_sh LR ((tendsto_const_nhds (x := d j₀)).add ((lE' (v j₀)).comp lκ))
  have L3 := (Lm.inner (𝕜 := ℝ) (((tendsto_const_nhds (x := a)).add L1).sub L2)).add
    ((tendsto_const_nhds (x := s)).inner (𝕜 := ℝ) ((Lo.add (tendsto_sh LA (Lv (v i₀) (d i₀)))).sub (tendsto_sh LR (Lv (v j₀) (d j₀)))))
  refine absurd (le_of_tendsto' L3 fun k => ?_) (not_le.2 hpos)
  have g1 := h1 k j₀
  have g2 := h2 k
  have tk := ht (κ k)
  obtain ⟨T, hT⟩ : ∃ T, T = t (κ k) := ⟨_, rfl⟩
  have key := fun M x y z => smul_sh_quotient (T := T) (by rw [hT]; exact tk.ne') M x y z
  simp only [Function.comp_apply]
  rw [← hT] at g1 g2 tk ⊢
  refine le_of_mul_le_mul_left (a := T) ?_ tk
  have pull : ∀ x y : ℝ², T * ⟪x, y⟫ = ⟪x, T • y⟫ := fun x y => (real_inner_smul_right x y T).symm
  rw [mul_zero, mul_add, pull (m (κ k)), smul_sub, smul_add, key, key]
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left] at g1 g2 ⊢
  linarith

theorem _root_.MinimalityExtra.closingMoveKeepsNopert : ClosingMoveKeepsNopert := by
  intro n v d hv hr hF
  have := nonempty_of_spans hv.interior_nonempty
  obtain ⟨r, hr0, hint⟩ := VertexSplitting.exists_interior_nonempty hv.interior_nonempty
  have lim : ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 0) → ∀ i, Tendsto (fun k => v i + t k • d i) atTop (𝓝 (v i)) := fun lt i => by
    simpa using (tendsto_const_nhds (x := v i)).add (lt.smul_const (d i))
  by_contra hcon
  have key : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧ ¬ SpansNopert fun i => v i + t • d i := by
    intro k
    by_contra hk
    push Not at hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun t ht => hk t ht.1 ht.2⟩
  choose t ht0 ht1 hbad using key
  have lt : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k => (ht0 k).le) (fun k => (ht1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => Metric.tendsto_nhds.1 (lim lt i) r hr0)
  have pass : ∀ k, ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass (fun i => v i + t (k + N) • d i) Ri o Ro := by
    intro k
    by_contra hk
    refine hbad (k + N) ⟨not_coplanar_of_interior_range (hint _ fun i => ?_), fun hR => hk (exists_pass_of_isRupert hR)⟩
    rw [← dist_eq_norm]; exact hN _ (Nat.le_add_left _ _) i
  choose Ri hRi Ro hRo o hp using pass
  have lt' : Tendsto (fun k => t (k + N)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).2 lt
  obtain ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, hfit⟩ := exists_limit_pose (lim lt') hRi hRo hp
  have t1 := hφ.tendsto_atTop
  by_cases hAR : A = R
  · subst hAR
    exact Rigid.no_limit (v := v) hr (fun i => (lim lt' i).comp t1) (fun k => hRi (φ k)) (fun k => hRo (φ k))
      (by simpa using lA.sub lR) fun k => hp (φ k)
  · exact no_limit_of_closesFit hv (fun k => ht0 (φ k + N)) (lt'.comp t1) (fun k => hRi (φ k)) (fun k => hRo (φ k))
      (fun k => hp (φ k)) lA lR lo (hF A hA R hR o₀ hfit hAR)

end Robust
