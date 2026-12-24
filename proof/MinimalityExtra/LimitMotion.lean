module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.RigidAtView
import MinimalityExtra.PassageSymmetry
import Mathlib.Analysis.Matrix.Normed

/-!
# The limit motion of a sequence of passages

Let `w k → v`, and let `w k` have a passage with the rotations `Ri k`, `Ro k` and the offset `o k`, where both rotations tend to `R`. Divide the
differences of the two poses by their size. A subsequence of the quotients has a limit `(B, τ) ≠ 0` (`exists_limit_motion`), and for each screen
direction some extreme point of `v` does not move outward (`exists_row`). `exists_axis` writes the limit as an infinitesimal rotation and a
translation in space. `RigidAt.no_limit` uses the same facts; here they are separate, so that more can be said about the limit motion.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {ι : Type*}

/-- **The limit motion.** The differences of the two poses, multiplied by suitable factors `c k`, have a limit that is not zero. -/
theorem exists_limit_motion [Finite ι] [Nonempty ι] {R : M₃} {w : ℕ → ι → ℝ³} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²}
    (lR₀ : Tendsto Ro atTop (𝓝 R)) (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3) (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (B : M₃) (τ : ℝ²), StrictMono φ ∧ (∀ k, 0 < c k) ∧ Bᵀ * R + Rᵀ * B = 0 ∧ (B ≠ 0 ∨ τ ≠ 0) ∧
      Tendsto (fun k => c k • (Ri (φ k) - Ro (φ k))) atTop (𝓝 B) ∧ Tendsto (fun k => c k • o (φ k)) atTop (𝓝 τ) := by
  let D : ℕ → M₃ × ℝ² := fun k => (Ri k - Ro k, o k)
  have hD : ∀ k, 0 < ‖D k‖ := by
    intro k
    rw [norm_pos_iff]
    intro h0
    have h1 : Ri k - Ro k = 0 := congrArg Prod.fst h0
    have h2 : o k = 0 := congrArg Prod.snd h0
    have hm : (!₂[1, 0] : ℝ²) ≠ 0 := fun h => by simpa using congrArg (fun x : ℝ² => x 0) h
    obtain ⟨i, -, hi⟩ := (hp k).exists_extreme_inward hm
    have h3 : sh 0 (w k i) = 0 := by ext j; fin_cases j <;> simp [sh_eq]
    rw [h1, h2, h3, add_zero, inner_zero_right] at hi
    exact lt_irrefl _ hi
  let E : ℕ → M₃ × ℝ² := fun k => ‖D k‖⁻¹ • D k
  have hE : ∀ k, E k ∈ Metric.sphere (0 : M₃ × ℝ²) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hD k).ne']
  have hanti : ∀ k, (E k).1ᵀ * Ro k + (Ro k)ᵀ * (E k).1 = -((E k).1ᵀ * (Ri k - Ro k)) := by
    intro k
    have e1 : (E k).1 = ‖D k‖⁻¹ • (Ri k - Ro k) := rfl
    have e2 : (Ri k - Ro k)ᵀ * Ro k + (Ro k)ᵀ * (Ri k - Ro k) = -((Ri k - Ro k)ᵀ * (Ri k - Ro k)) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
        transpose_mul_self_of_mem (hRi k), transpose_mul_self_of_mem (hRo k)]
      abel
    rw [e1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e2, smul_neg]
  obtain ⟨⟨B, τ⟩, hBτ, φ, hφ, lE⟩ := (isCompact_sphere (0 : M₃ × ℝ²) 1).tendsto_subseq hE
  have hφ' := hφ.tendsto_atTop
  have lB : Tendsto (fun k => (E (φ k)).1) atTop (𝓝 B) := (continuous_fst.tendsto _).comp lE
  have lτ : Tendsto (fun k => (E (φ k)).2) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lE
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := lR₀.comp hφ'
  have lBt : Tendsto (fun k => (E (φ k)).1ᵀ) atTop (𝓝 Bᵀ) := ((continuous_id.matrix_transpose).tendsto B).comp lB
  have lRt : Tendsto (fun k => (Ro (φ k))ᵀ) atTop (𝓝 Rᵀ) := ((continuous_id.matrix_transpose).tendsto R).comp lR
  refine ⟨φ, fun k => ‖D (φ k)‖⁻¹, B, τ, hφ, fun k => inv_pos.2 (hD _), ?_, ?_, lB, lτ⟩
  · have l1 := (lBt.mul lR).add (lRt.mul lB)
    have l2 := (lBt.mul (hd.comp hφ')).neg
    rw [mul_zero, neg_zero] at l2
    exact tendsto_nhds_unique l1 (l2.congr fun k => (hanti (φ k)).symm)
  · by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2, mem_sphere_zero_iff_norm] at hBτ
    simp at hBτ

/-- **The rows of the limit motion.** In each screen direction some extreme point of the limit solid does not move outward. -/
theorem exists_row [Finite ι] [Nonempty ι] {v : ι → ℝ³} {R B : M₃} {τ : ℝ²} {w : ℕ → ι → ℝ³} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {c : ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i))) (lR : Tendsto Ro atTop (𝓝 R)) (hc : ∀ k, 0 < c k)
    (lB : Tendsto (fun k => c k • (Ri k - Ro k)) atTop (𝓝 B)) (lτ : Tendsto (fun k => c k • o k) atTop (𝓝 τ))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) {m : ℝ²} (hm : m ≠ 0) :
    ∃ i, (∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫) ∧ ⟪m, τ + sh B (v i)⟫ ≤ 0 := by
  by_contra! hcon
  have hev : ∀ᶠ k in atTop, ∀ i, ¬ ((∀ j, ⟪m, sh (Ro k) (w k j)⟫ ≤ ⟪m, sh (Ro k) (w k i)⟫) ∧
      ⟪m, o k + sh (Ri k - Ro k) (w k i)⟫ < 0) := by
    rw [eventually_all]
    intro i
    by_cases hi : ∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫
    · have l : Tendsto (fun k => ⟪m, c k • o k + sh (c k • (Ri k - Ro k)) (w k i)⟫) atTop (𝓝 ⟪m, τ + sh B (v i)⟫) :=
        tendsto_const_nhds.inner (lτ.add (tendsto_sh lB (hw i)))
      filter_upwards [l.eventually (lt_mem_nhds (hcon i hi))] with k hk h2
      rw [sh_smul, ← smul_add, inner_smul_right] at hk
      exact lt_asymm h2.2 (pos_of_mul_pos_right hk (hc k).le)
    · push Not at hi
      obtain ⟨j, hj⟩ := hi
      have l : ∀ i, Tendsto (fun k => ⟪m, sh (Ro k) (w k i)⟫) atTop (𝓝 ⟪m, sh R (v i)⟫) :=
        fun i => tendsto_const_nhds.inner (tendsto_sh lR (hw i))
      filter_upwards [(l i).eventually_lt (l j) hj] with k hk h2
      exact absurd (h2.1 j) (not_le.mpr hk)
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨i, hi⟩ := (hp k).exists_extreme_inward hm
  exact hk i hi

/-- In the plane orthogonal to the view, a rotation keeps the products. -/
theorem inner_sh_of_view {R : M₃} (hR : R ∈ SO3) {n : ℝ³} (hn : ⟪n, view R⟫ = 0) (x : ℝ³) : ⟪sh R n, sh R x⟫ = ⟪n, x⟫ := by
  have hn2 : (R.toEuclideanLin n) 2 = 0 := by
    rw [view, inner_transpose, inner3] at hn; simpa using hn
  rw [sh, sh, inner_proj hn2, ← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp

/-- **An infinitesimal motion of the pose, in the coordinates of the solid.** -/
theorem exists_axis {R B : M₃} (hR : R ∈ SO3) (hB : Bᵀ * R + Rᵀ * B = 0) (hB0 : B ≠ 0) (τ : ℝ²) :
    ∃ ω σ : ℝ³, ω ≠ 0 ∧ ∀ n x : ℝ³, ⟪n, view R⟫ = 0 → ⟪sh R n, τ + sh B x⟫ = ⟪n, MinimalityExtra.cross ω x + σ⟫ := by
  have hRR : Rᵀ * R = 1 := transpose_mul_self_of_mem hR
  have hRR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hRR
  obtain ⟨A, hA⟩ : ∃ A, A = Rᵀ * B := ⟨_, rfl⟩
  have hBA : B = R * A := by rw [hA, ← Matrix.mul_assoc, hRR', Matrix.one_mul]
  have hanti : ∀ i j, A j i + A i j = 0 := by
    have h1 : Aᵀ + A = 0 := by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose]; exact hB
    intro i j
    simpa using congrFun (congrFun h1 i) j
  have h00 := hanti 0 0
  have h11 := hanti 1 1
  have h22 := hanti 2 2
  have h01 := hanti 0 1
  have h02 := hanti 0 2
  have h12 := hanti 1 2
  refine ⟨!₂[A 2 1, A 0 2, A 1 0], Rᵀ.toEuclideanLin (!₂[τ 0, τ 1, 0] : ℝ³), fun h0 => hB0 ?_, fun n x hn => ?_⟩
  · have e0 : A 2 1 = 0 := by simpa using congrArg (fun x : ℝ³ => x 0) h0
    have e1 : A 0 2 = 0 := by simpa using congrArg (fun x : ℝ³ => x 1) h0
    have e2 : A 1 0 = 0 := by simpa using congrArg (fun x : ℝ³ => x 2) h0
    have : A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [hBA, this, Matrix.mul_zero]
  · have hcross : MinimalityExtra.cross !₂[A 2 1, A 0 2, A 1 0] x = A.toEuclideanLin x := by
      ext i
      rw [tel_apply]
      fin_cases i <;> simp [MinimalityExtra.cross]
      · linear_combination (-(x 0) / 2) * h00 - x 1 * h01
      · linear_combination (-(x 1) / 2) * h11 - x 2 * h12
      · linear_combination (-(x 2) / 2) * h22 - x 0 * h02
    have hn2 : (R.toEuclideanLin n) 2 = 0 := by
      rw [view, inner_transpose, inner3] at hn; simpa using hn
    have h2 : τ + sh B x = proj_xy ((!₂[τ 0, τ 1, 0] : ℝ³) + B.toEuclideanLin x) := by
      ext k; fin_cases k <;> simp [sh, proj_xy]
    rw [h2, sh, inner_proj hn2, ← inner_transpose, map_add, ← MinimalityExtra.tel_mul, ← hA, add_comm, ← hcross]

end Robust
