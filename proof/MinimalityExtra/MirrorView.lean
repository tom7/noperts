module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Views close to the normal of a mirror

Points `v i` of space are given, with the mirror `x₂ ↦ -x₂`. Look along the normal of the mirror. The points of a mirror pair have
the same shadow, so the solid is not rigid there: to first order the view can be tilted in every direction. But let `M`, `M'` be two
poses with views close to the normal, and write `n`, `n'` for the shadows of the unit normal. The rows of a rotation are
orthonormal, so `A Aᵀ + n nᵀ = 1 = A' A'ᵀ + n' n'ᵀ`, where `A`, `A'` are the parts of the poses in the mirror plane. If the shadow of `M'` fits
into the shadow of `M`, then an extreme mirror pair with the distance `h` from the plane gives, in the direction `m`,

  `m·(o + (A' - A) v) ≤ h (|m·n| - |m·n'|)`,

and `(m·n)² - (m·n')²` is the change of `|Aᵀ m|²`. So everything is a condition on the motion `A' - A`, `o` in the plane, and one
limit (the normalized motion) is enough. `RigidAlong` is the condition on this limit, and `exists_radius` is the result: near the normal
the only fits are the trivial one and its mirror image, for all solids with a mirror close to `v`.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace MirrorView

open Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {ι : Type*}

/-- The condition on the limit. The plane motion is `x ↦ (e, f) + (a, b; c, d) x`. Suppose that for each direction `m` some
extreme point in the mirror plane does not move outward, or the form `m·(a, b; c, d) m` is not negative and there is an extreme mirror pair.
Then the motion is zero. -/
def RigidAlong (v : ι → ℝ³) : Prop :=
  ∀ a b c d e f : ℝ, (∀ m0 m1 : ℝ, ∃ i, (∀ j, m0 * v j 0 + m1 * v j 1 ≤ m0 * v i 0 + m1 * v i 1) ∧
      (v i 2 = 0 → m0 * (e + a * v i 0 + b * v i 1) + m1 * (f + c * v i 0 + d * v i 1) ≤ 0) ∧
      (v i 2 ≠ 0 → 0 ≤ a * m0 ^ 2 + (b + c) * m0 * m1 + d * m1 ^ 2)) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0

/-- The plane part of the motion. -/
def flat (D : M₃) : M₃ := !![D 0 0, D 0 1, 0; D 1 0, D 1 1, 0; 0, 0, 0]

/-- The motion of `x` in the direction `m`. -/
def out (m0 m1 : ℝ) (B : M₃) (τ : ℝ²) (x : ℝ³) : ℝ :=
  m0 * (τ 0 + B 0 0 * x 0 + B 0 1 * x 1) + m1 * (τ 1 + B 1 0 * x 0 + B 1 1 * x 1)

/-- The row of a mirror pair. -/
def gap (m0 m1 : ℝ) (M M' B : M₃) (τ : ℝ²) (x : ℝ³) : ℝ :=
  x 2 ^ 2 * (((M 0 0 + M' 0 0) * m0 + (M 1 0 + M' 1 0) * m1) * (B 0 0 * m0 + B 1 0 * m1)
      + ((M 0 1 + M' 0 1) * m0 + (M 1 1 + M' 1 1) * m1) * (B 0 1 * m0 + B 1 1 * m1))
    - out m0 m1 B τ x * (x 2 * (m0 * M 0 2 + m1 * M 1 2) + |x 2 * (m0 * M' 0 2 + m1 * M' 1 2)|)

/-- The rows of `M` are orthonormal. -/
theorem rows {M : M₃} (h : M * Mᵀ = 1) : M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 = 1 ∧ M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 = 1 ∧
    M 0 0 * M 1 0 + M 0 1 * M 1 1 + M 0 2 * M 1 2 = 0 := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  have h2 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `w` has the mirror `x₂ ↦ -x₂`, which acts on the indices as `σ`. -/
def Mirror (σ : ι → ι) (w : ι → ℝ³) : Prop := ∀ i, w (σ i) 0 = w i 0 ∧ w (σ i) 1 = w i 1 ∧ w (σ i) 2 = -w i 2

/-- In each direction, no inner point is farther out than all outer points. -/
def Fits (w : ι → ℝ³) (M' : M₃) (o : ℝ²) (M : M₃) : Prop :=
  ∀ m0 m1 : ℝ, ∀ i, ∃ j, m0 * (o 0 + sh M' (w i) 0) + m1 * (o 1 + sh M' (w i) 1) ≤ m0 * sh M (w j) 0 + m1 * sh M (w j) 1

theorem sh0 (M : M₃) (x : ℝ³) : sh M x 0 = M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 := by simp [sh_eq]
theorem sh1 (M : M₃) (x : ℝ³) : sh M x 1 = M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 := by simp [sh_eq]

/-- The rows of one fit, divided by the size `ρ` of the motion. -/
theorem Fits.row [Finite ι] [Nonempty ι] {w : ι → ℝ³} {σ : ι → ι} (hw : Mirror σ w) {M M' : M₃} {o : ℝ²} (hM : M * Mᵀ = 1)
    (hM' : M' * M'ᵀ = 1) (hf : Fits w M' o M) {ρ : ℝ} (hρ : 0 < ρ) {B : M₃} {τ : ℝ²}
    (hB : ∀ i j : Fin 2, M' i.castSucc j.castSucc - M i.castSucc j.castSucc = ρ * B i.castSucc j.castSucc)
    (hτ : ∀ i, o i = ρ * τ i) (m0 m1 : ℝ) :
    ∃ i, (∀ j, m0 * sh M (w j) 0 + m1 * sh M (w j) 1 ≤ m0 * sh M (w i) 0 + m1 * sh M (w i) 1) ∧
      (w i 2 = 0 → out m0 m1 B τ (w i) ≤ 0) ∧ 0 ≤ gap m0 m1 M M' B τ (w i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => m0 * sh M (w j) 0 + m1 * sh M (w j) 1
  have b00 : M' 0 0 - M 0 0 = ρ * B 0 0 := hB 0 0
  have b01 : M' 0 1 - M 0 1 = ρ * B 0 1 := hB 0 1
  have b10 : M' 1 0 - M 1 0 = ρ * B 1 0 := hB 1 0
  have b11 : M' 1 1 - M 1 1 = ρ * B 1 1 := hB 1 1
  have o0 := hτ 0
  have o1 := hτ 1
  obtain ⟨j, hj⟩ := hf m0 m1 i
  obtain ⟨j', hj'⟩ := hf m0 m1 (σ i)
  have k1 := hj.trans (hi j)
  have k2 := hj'.trans (hi j')
  have k3 := hi (σ i)
  obtain ⟨s0, s1, s2⟩ := hw i
  simp only [sh0, sh1, s0, s1, s2] at k1 k2 k3
  obtain ⟨X, hX⟩ : ∃ X, X = w i 2 * (m0 * M 0 2 + m1 * M 1 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w i 2 * (m0 * M' 0 2 + m1 * M' 1 2) := ⟨_, rfl⟩
  have hr : ρ * out m0 m1 B τ (w i) = m0 * (o 0 + (M' 0 0 - M 0 0) * w i 0 + (M' 0 1 - M 0 1) * w i 1)
      + m1 * (o 1 + (M' 1 0 - M 1 0) * w i 0 + (M' 1 1 - M 1 1) * w i 1) := by
    rw [b00, b01, b10, b11, o0, o1, out]; ring
  have r1 : ρ * out m0 m1 B τ (w i) + Y ≤ X := by rw [hr, hX, hY]; linear_combination k1
  have r2 : ρ * out m0 m1 B τ (w i) - Y ≤ X := by rw [hr, hX, hY]; linear_combination k2
  have r3 : 0 ≤ X := by rw [hX]; linear_combination k3 / 2
  have r4 : ρ * out m0 m1 B τ (w i) + |Y| ≤ X := by
    have h : |Y| ≤ X - ρ * out m0 m1 B τ (w i) := abs_le.2 ⟨by linarith only [r2], by linarith only [r1]⟩
    linarith only [h]
  refine ⟨i, hi, fun h0 => ?_, ?_⟩
  · have x0 : X = 0 := by rw [hX, h0, zero_mul]
    have y0 : Y = 0 := by rw [hY, h0, zero_mul]
    rw [x0, y0, add_zero] at r1
    exact nonpos_of_mul_nonpos_right r1 hρ
  · obtain ⟨p0, p1, p2⟩ := rows hM
    obtain ⟨q0, q1, q2⟩ := rows hM'
    refine nonneg_of_mul_nonneg_right ?_ hρ
    have h1 : ρ * gap m0 m1 M M' B τ (w i) = (X ^ 2 - Y ^ 2) - ρ * out m0 m1 B τ (w i) * (X + |Y|) := by
      unfold gap
      rw [← hX, ← hY]
      have h2 : X ^ 2 - Y ^ 2 = w i 2 ^ 2 * (((M 0 0 + M' 0 0) * m0 + (M 1 0 + M' 1 0) * m1)
          * ((M' 0 0 - M 0 0) * m0 + (M' 1 0 - M 1 0) * m1)
          + ((M 0 1 + M' 0 1) * m0 + (M 1 1 + M' 1 1) * m1) * ((M' 0 1 - M 0 1) * m0 + (M' 1 1 - M 1 1) * m1)) := by
        rw [hX, hY]
        linear_combination w i 2 ^ 2 * (m0 ^ 2 * (p0 - q0) + m1 ^ 2 * (p1 - q1) + 2 * m0 * m1 * (p2 - q2))
      rw [h2, b00, b01, b10, b11]
      ring
    rw [h1, ← sq_abs Y]
    have h2 := mul_le_mul_of_nonneg_right r4 (add_nonneg r3 (abs_nonneg Y))
    linear_combination h2

/-- A limit pose that looks along the normal. -/
theorem cols {L : M₃} (h : L * Lᵀ = 1) (h0 : L 0 2 = 0) (h1 : L 1 2 = 0) :
    L 0 0 ^ 2 + L 1 0 ^ 2 = 1 ∧ L 0 1 ^ 2 + L 1 1 ^ 2 = 1 ∧ L 0 0 * L 0 1 + L 1 0 * L 1 1 = 0 := by
  obtain ⟨p0, p1, p2⟩ := rows h
  rw [h0] at p0 p2
  rw [h1] at p1
  obtain ⟨a, ha⟩ : ∃ a, a = L 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = L 0 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = L 1 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = L 1 1 := ⟨_, rfl⟩
  rw [← ha, ← hb] at p0
  rw [← hc, ← hd] at p1
  rw [← ha, ← hb, ← hc, ← hd] at p2 ⊢
  have e0 : a ^ 2 + b ^ 2 = 1 := by linarith
  have e1 : c ^ 2 + d ^ 2 = 1 := by linarith
  have e2 : a * c + b * d = 0 := by linarith
  have f0 : a ^ 2 = d ^ 2 := by linear_combination d ^ 2 * e0 - a ^ 2 * e1 + (a * c - b * d) * e2
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination (a * d + b * c) * e2 - c * d * e0 - a * b * e1

/-- No sequence of motions that are not zero has poses that tend to a view along the normal. -/
theorem no_limit [Finite ι] [Nonempty ι] {v : ι → ℝ³} {σ : ι → ι} (hv : ∀ i, v i 2 = 0 → σ i = i) (H : RigidAlong v)
    {w : ℕ → ι → ℝ³} (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i))) (hs : ∀ k, Mirror σ (w k)) {M M' : ℕ → M₃} {L : M₃}
    {o : ℕ → ℝ²} (hM : ∀ k, M k * (M k)ᵀ = 1) (hM' : ∀ k, M' k * (M' k)ᵀ = 1) (lM : Tendsto M atTop (𝓝 L))
    (h0 : L 0 2 = 0) (h1 : L 1 2 = 0) (hd : Tendsto (fun k => M' k - M k) atTop (𝓝 0)) (hf : ∀ k, Fits (w k) (M' k) (o k) (M k))
    (hne : ∀ k, (flat (M' k - M k), o k) ≠ (0 : M₃ × ℝ²)) : False := by
  have hL : L * Lᵀ = 1 := by
    have l1 : Tendsto (fun k => M k * (M k)ᵀ) atTop (𝓝 (L * Lᵀ)) :=
      lM.mul (((continuous_id.matrix_transpose).tendsto L).comp lM)
    exact tendsto_nhds_unique l1 (tendsto_const_nhds.congr fun k => (hM k).symm)
  let D : ℕ → M₃ × ℝ² := fun k => (flat (M' k - M k), o k)
  have hD : ∀ k, 0 < ‖D k‖ := fun k => norm_pos_iff.2 (hne k)
  let E : ℕ → M₃ × ℝ² := fun k => ‖D k‖⁻¹ • D k
  have hE : ∀ k, E k ∈ Metric.sphere (0 : M₃ × ℝ²) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hD k).ne']
  have hDE : ∀ k, D k = ‖D k‖ • E k := fun k => (smul_inv_smul₀ (hD k).ne' _).symm
  obtain ⟨⟨B, τ⟩, hBτ, φ, hφ, lE⟩ := (isCompact_sphere (0 : M₃ × ℝ²) 1).tendsto_subseq hE
  have hφ' := hφ.tendsto_atTop
  have lM' : Tendsto M' atTop (𝓝 L) := by simpa using hd.add lM
  have lT : ∀ i, Tendsto (fun k => ((M (φ k), M' (φ k)), (E (φ k), w (φ k) i))) atTop (𝓝 ((L, L), ((B, τ), v i))) := fun i =>
    ((lM.comp hφ').prodMk_nhds (lM'.comp hφ')).prodMk_nhds (lE.prodMk_nhds ((hw i).comp hφ'))
  have lim : ∀ i {G : (M₃ × M₃) × ((M₃ × ℝ²) × ℝ³) → ℝ}, Continuous G →
      Tendsto (fun k => G ((M (φ k), M' (φ k)), (E (φ k), w (φ k) i))) atTop (𝓝 (G ((L, L), ((B, τ), v i)))) :=
    fun i G hG => (hG.tendsto _).comp (lT i)
  -- the third column of the limit is zero
  have hcol : ∀ i : Fin 3, B i 2 = 0 ∧ B 2 i = 0 := by
    intro i
    have e : ∀ k, (E k).1 i 2 = 0 ∧ (E k).1 2 i = 0 := by
      intro k
      change ‖D k‖⁻¹ * flat (M' k - M k) i 2 = 0 ∧ ‖D k‖⁻¹ * flat (M' k - M k) 2 i = 0
      fin_cases i <;> simp [flat]
    have i0 : ι := Classical.arbitrary ι
    exact ⟨tendsto_nhds_unique (lim i0 (G := fun p => p.2.1.1 i 2) (by fun_prop))
        (tendsto_const_nhds.congr fun k => (e (φ k)).1.symm),
      tendsto_nhds_unique (lim i0 (G := fun p => p.2.1.1 2 i) (by fun_prop))
        (tendsto_const_nhds.congr fun k => (e (φ k)).2.symm)⟩
  obtain ⟨c0, c1, c2⟩ := cols hL h0 h1
  obtain ⟨p0, p1, p2⟩ := rows hL
  rw [h0] at p0 p2
  rw [h1] at p1
  have key := H (L 0 0 * B 0 0 + L 1 0 * B 1 0) (L 0 0 * B 0 1 + L 1 0 * B 1 1) (L 0 1 * B 0 0 + L 1 1 * B 1 0)
    (L 0 1 * B 0 1 + L 1 1 * B 1 1) (L 0 0 * τ 0 + L 1 0 * τ 1) (L 0 1 * τ 0 + L 1 1 * τ 1) ?_
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
    have z00 : B 0 0 = 0 := by linear_combination L 0 0 * k1 + L 0 1 * k3 - B 0 0 * p0 - B 1 0 * p2
    have z10 : B 1 0 = 0 := by linear_combination L 1 0 * k1 + L 1 1 * k3 - B 1 0 * p1 - B 0 0 * p2
    have z01 : B 0 1 = 0 := by linear_combination L 0 0 * k2 + L 0 1 * k4 - B 0 1 * p0 - B 1 1 * p2
    have z11 : B 1 1 = 0 := by linear_combination L 1 0 * k2 + L 1 1 * k4 - B 1 1 * p1 - B 0 1 * p2
    have t0 : τ 0 = 0 := by linear_combination L 0 0 * k5 + L 0 1 * k6 - τ 0 * p0 - τ 1 * p2
    have t1 : τ 1 = 0 := by linear_combination L 1 0 * k5 + L 1 1 * k6 - τ 1 * p1 - τ 0 * p2
    have hB0 : B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [z00, z01, (hcol 0).1, z10, z11, (hcol 1).1, (hcol 0).2, (hcol 1).2, (hcol 2).1]
    have hτ0 : τ = 0 := by
      ext i
      fin_cases i
      exacts [t0, t1]
    rw [hB0, hτ0, mem_sphere_zero_iff_norm] at hBτ
    simp at hBτ
  · intro m0 m1
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ : ∃ x, x = L 0 0 * m0 + L 0 1 * m1 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = L 1 0 * m0 + L 1 1 * m1 := ⟨_, rfl⟩
    have hsh : ∀ j, x * sh L (v j) 0 + y * sh L (v j) 1 = m0 * v j 0 + m1 * v j 1 := by
      intro j
      rw [sh0, sh1, h0, h1, hx, hy]
      linear_combination (m0 * v j 0) * c0 + (m1 * v j 1) * c1 + (m0 * v j 1 + m1 * v j 0) * c2
    have csh : ∀ (r : Fin 2), Continuous fun p : (M₃ × M₃) × ((M₃ × ℝ²) × ℝ³) => sh p.1.1 p.2.2 r := by
      intro r
      fin_cases r
      · simp only [Fin.zero_eta, sh0]; fun_prop
      · simp only [Fin.mk_one, sh1]; fun_prop
    have hev : ∀ᶠ k in atTop, ∀ i, ¬ ((∀ j, x * sh (M (φ k)) (w (φ k) j) 0 + y * sh (M (φ k)) (w (φ k) j) 1 ≤
        x * sh (M (φ k)) (w (φ k) i) 0 + y * sh (M (φ k)) (w (φ k) i) 1) ∧
        (w (φ k) i 2 = 0 → out x y (E (φ k)).1 (E (φ k)).2 (w (φ k) i) ≤ 0) ∧
        0 ≤ gap x y (M (φ k)) (M' (φ k)) (E (φ k)).1 (E (φ k)).2 (w (φ k) i)) := by
      rw [eventually_all]
      intro i
      by_cases hi : ∀ j, m0 * v j 0 + m1 * v j 1 ≤ m0 * v i 0 + m1 * v i 1
      · by_cases hz : v i 2 = 0
        · have h3 : 0 < out x y B τ (v i) := by
            by_contra h4
            push Not at h4
            obtain ⟨h5, -⟩ := hcon i hi fun _ => by
              refine le_trans (le_of_eq ?_) h4
              rw [out, hx, hy]; ring
            exact h5 hz
          have l := lim i (G := fun p => out x y p.2.1.1 p.2.1.2 p.2.2) (by unfold out; fun_prop)
          filter_upwards [l.eventually (lt_mem_nhds h3)] with k hk h2
          refine absurd (h2.2.1 ?_) (not_le.2 hk)
          have := (hs (φ k) i).2.2
          rw [hv i hz] at this
          linarith
        · obtain ⟨-, h3⟩ := hcon i hi fun h => absurd h hz
          have h4 : gap x y L L B τ (v i) < 0 := by
            have h5 : gap x y L L B τ (v i) = 2 * v i 2 ^ 2 * ((L 0 0 * B 0 0 + L 1 0 * B 1 0) * m0 ^ 2
                + (L 0 0 * B 0 1 + L 1 0 * B 1 1 + (L 0 1 * B 0 0 + L 1 1 * B 1 0)) * m0 * m1
                + (L 0 1 * B 0 1 + L 1 1 * B 1 1) * m1 ^ 2) := by
              rw [gap, h0, h1]
              simp only [mul_zero, add_zero, abs_zero, sub_zero]
              have e0 : L 0 0 * x + L 1 0 * y = m0 := by rw [hx, hy]; linear_combination m0 * c0 + m1 * c2
              have e1 : L 0 1 * x + L 1 1 * y = m1 := by rw [hx, hy]; linear_combination m1 * c1 + m0 * c2
              have e2 : ((L 0 0 + L 0 0) * x + (L 1 0 + L 1 0) * y) = 2 * m0 := by linear_combination 2 * e0
              have e3 : ((L 0 1 + L 0 1) * x + (L 1 1 + L 1 1) * y) = 2 * m1 := by linear_combination 2 * e1
              rw [e2, e3, hx, hy]; ring
            rw [h5]
            exact mul_neg_of_pos_of_neg (by positivity) h3
          have l := lim i (G := fun p => gap x y p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) (by unfold gap out; fun_prop)
          filter_upwards [l.eventually (gt_mem_nhds h4)] with k hk h2
          exact absurd h2.2.2 (not_le.2 hk)
      · push Not at hi
        obtain ⟨j, hj⟩ := hi
        rw [← hsh, ← hsh] at hj
        have l : ∀ i, Tendsto (fun k => x * sh (M (φ k)) (w (φ k) i) 0 + y * sh (M (φ k)) (w (φ k) i) 1) atTop
            (𝓝 (x * sh L (v i) 0 + y * sh L (v i) 1)) := fun i =>
          lim i (G := fun p => x * sh p.1.1 p.2.2 0 + y * sh p.1.1 p.2.2 1)
            ((continuous_const.mul (csh 0)).add (continuous_const.mul (csh 1)))
        filter_upwards [(l i).eventually_lt (l j) hj] with k hk h2
        exact absurd (h2.1 j) (not_le.mpr hk)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨i, hi⟩ := (hf (φ k)).row (hs (φ k)) (hM _) (hM' _) (hD (φ k)) (B := (E (φ k)).1) (τ := (E (φ k)).2)
      (by
        intro i j
        have := congrFun (congrFun (congrArg Prod.fst (hDE (φ k))) i.castSucc) j.castSucc
        change flat (M' (φ k) - M (φ k)) _ _ = ‖D (φ k)‖ * (E (φ k)).1 _ _ at this
        rw [← this]
        fin_cases i <;> fin_cases j <;> simp [flat])
      (fun i => congrArg (fun p : M₃ × ℝ² => p.2 i) (hDE (φ k))) x y
    exact hk i hi

/-- If the plane motion is zero, the fit is trivial or it is the mirror image of the trivial fit. -/
theorem eq_or_neg {M M' : M₃} (hM : M * Mᵀ = 1) (hM' : M' * M'ᵀ = 1) (h : flat (M' - M) = 0) :
    (∀ x, sh M' x = sh M x) ∨ ∀ x y : ℝ³, y 0 = x 0 → y 1 = x 1 → y 2 = -x 2 → sh M' x = sh M y := by
  have e00 : M' 0 0 = M 0 0 := by have := congrFun (congrFun h 0) 0; simp [flat] at this; linarith
  have e01 : M' 0 1 = M 0 1 := by have := congrFun (congrFun h 0) 1; simp [flat] at this; linarith
  have e10 : M' 1 0 = M 1 0 := by have := congrFun (congrFun h 1) 0; simp [flat] at this; linarith
  have e11 : M' 1 1 = M 1 1 := by have := congrFun (congrFun h 1) 1; simp [flat] at this; linarith
  obtain ⟨p0, p1, p2⟩ := rows hM
  obtain ⟨q0, q1, q2⟩ := rows hM'
  rw [e00, e01] at q0
  rw [e10, e11] at q1
  rw [e00, e01, e10, e11] at q2
  have f0 : (M' 0 2 - M 0 2) * (M' 0 2 + M 0 2) = 0 := by linear_combination q0 - p0
  have f1 : (M' 1 2 - M 1 2) * (M' 1 2 + M 1 2) = 0 := by linear_combination q1 - p1
  have f2 : M' 0 2 * M' 1 2 = M 0 2 * M 1 2 := by linear_combination q2 - p2
  have key : (M' 0 2 = M 0 2 ∧ M' 1 2 = M 1 2) ∨ (M' 0 2 = -M 0 2 ∧ M' 1 2 = -M 1 2) := by
    rcases mul_eq_zero.1 f0 with g0 | g0 <;> rcases mul_eq_zero.1 f1 with g1 | g1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · have a0 : M' 0 2 = M 0 2 := by linarith
      have a1 : M' 1 2 = -M 1 2 := by linarith
      rw [a0, a1] at f2
      rcases mul_eq_zero.1 (by linarith : M 0 2 * M 1 2 = 0) with g | g
      · exact Or.inr ⟨by rw [a0, g, neg_zero], a1⟩
      · exact Or.inl ⟨a0, by rw [a1, g, neg_zero]⟩
    · have a0 : M' 0 2 = -M 0 2 := by linarith
      have a1 : M' 1 2 = M 1 2 := by linarith
      rw [a0, a1] at f2
      rcases mul_eq_zero.1 (by linarith : M 0 2 * M 1 2 = 0) with g | g
      · exact Or.inl ⟨by rw [a0, g, neg_zero], a1⟩
      · exact Or.inr ⟨a0, by rw [a1, g, neg_zero]⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rcases key with ⟨g0, g1⟩ | ⟨g0, g1⟩
  · refine Or.inl fun x => ?_
    rw [sh_eq, sh_eq, e00, e01, e10, e11, g0, g1]
  · refine Or.inr fun x y h0 h1 h2 => ?_
    rw [sh_eq, sh_eq, e00, e01, e10, e11, g0, g1, h0, h1, h2]
    ext i; fin_cases i <;> simp

theorem isCompact_orth : IsCompact {M : M₃ | M * Mᵀ = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : M₃)) (r := 1)).subset fun M hM => ?_
  rw [mem_closedBall_zero_iff]
  exact entrywise_sup_norm_bound_of_unitary ((Matrix.mem_unitaryGroup_iff).2 (by simpa [Matrix.star_eq_conjTranspose] using hM))

/-- **Views close to the normal of a mirror.** Let `v` satisfy `RigidAlong`, and let every point of `v` in the mirror plane be fixed by `σ`. Then there
is a `δ > 0` such that for all `w` within `δ` of `v` with the mirror and for all views within `δ` of the normal: a shadow of `w` that
fits into this one, even with contact, after a change of the pose by less than `δ`, has offset zero, and it is the same shadow or the
shadow of the mirror image. -/
theorem exists_radius [Finite ι] [Nonempty ι] {v : ι → ℝ³} {σ : ι → ι} (hv : ∀ i, v i 2 = 0 → σ i = i) (H : RigidAlong v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < δ) → Mirror σ w → ∀ M M' : M₃, M * Mᵀ = 1 → M' * M'ᵀ = 1 →
      |M 0 2| < δ → |M 1 2| < δ → (∀ i j, |(M' - M) i j| < δ) → ∀ o, Fits w M' o M →
      o = 0 ∧ ((∀ x, sh M' x = sh M x) ∨ ∀ x y : ℝ³, y 0 = x 0 → y 1 = x 1 → y 2 = -x 2 → sh M' x = sh M y) := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < 1 / ((k : ℝ) + 1)) ∧ Mirror σ w ∧ ∃ M M' : M₃, M * Mᵀ = 1 ∧
      M' * M'ᵀ = 1 ∧ |M 0 2| < 1 / ((k : ℝ) + 1) ∧ |M 1 2| < 1 / ((k : ℝ) + 1) ∧ (∀ i j, |(M' - M) i j| < 1 / ((k : ℝ) + 1)) ∧
      ∃ o, Fits w M' o M ∧ (flat (M' - M), o) ≠ (0 : M₃ × ℝ²) := by
    intro k
    by_contra hk
    refine hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun w hw hs M M' hM hM' h0 h1 hd o hf => ?_⟩
    have h2 : (flat (M' - M), o) = (0 : M₃ × ℝ²) := by
      by_contra h3
      exact hk ⟨w, hw, hs, M, M', hM, hM', h0, h1, hd, o, hf, h3⟩
    exact ⟨congrArg Prod.snd h2, eq_or_neg hM hM' (congrArg Prod.fst h2)⟩
  choose w hw hs M M' hM hM' h0 h1 hd o hf hne using key
  have l0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨L, -, φ, hφ, lL⟩ := isCompact_orth.tendsto_subseq hM
  have hφ' := hφ.tendsto_atTop
  have z : ∀ i : Fin 3, (∀ k, |M k i 2| < 1 / ((k : ℝ) + 1)) → L i 2 = 0 := by
    intro i h
    have hc : Continuous fun N : M₃ => N i 2 := by fun_prop
    exact tendsto_nhds_unique ((hc.tendsto L).comp lL)
      (squeeze_zero_norm (fun k => (h (φ k)).le) (l0.comp hφ'))
  refine no_limit hv H (w := fun k => w (φ k)) (fun i => ?_) (fun k => hs (φ k)) (fun k => hM (φ k)) (fun k => hM' (φ k)) lL
    (z 0 h0) (z 1 h1) ?_ (fun k => hf (φ k)) fun k => hne (φ k)
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hw (φ k) i).le) (l0.comp hφ'))
  · exact squeeze_zero_norm (fun k => ((Matrix.norm_lt_iff Nat.one_div_pos_of_nat).mpr (hd (φ k))).le) (l0.comp hφ')

end MirrorView
