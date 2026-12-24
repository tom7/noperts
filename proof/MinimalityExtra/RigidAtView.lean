module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
import MinimalityExtra.PassageSymmetry
import Mathlib.Analysis.Matrix.Normed

/-!
# Rigidity to first order at some views only

`MinimalityExtra.RigidToFirstOrder` asks for rigidity at every view. A solid with a mirror never has it, but it can be
rigid at most views. Here `v` is rigid to first order at the views of a closed set `C`, and the conclusion is local:
no point family close to `v` has a passage whose outer view is close to `C` and whose two rotations are close to
each other (`Robust.exists_radius_at_views`). No symmetry is assumed, and nothing about other fits of `v`.

The proof is the one of `Robust.Rigid.no_limit`, which uses rigidity only at the limit view.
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

/-- The points `v` are rigid to first order at the view `u`: for each infinitesimal rotation `ω ≠ 0` and each
translation `τ` there is a direction `m` in the screen such that all points extreme in the direction `m` move
outward. -/
def RigidAt (v : ι → ℝ³) (u : ℝ³) : Prop :=
  ∀ ω τ : ℝ³, ω ≠ 0 → ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧
    ∀ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) → 0 < ⟪m, MinimalityExtra.cross ω (v i) + τ⟫

/-- The viewing direction of the pose `R`, in the coordinates of the solid. -/
noncomputable def view (R : M₃) : ℝ³ := Rᵀ.toEuclideanLin !₂[0, 0, 1]

/-- A nonzero infinitesimal motion `(B, τ)` at the pose `R` moves all extreme points outward in some
screen direction. -/
theorem RigidAt.exists_outward {v : ι → ℝ³} {R B : M₃} (h : RigidAt v (view R)) (hR : R ∈ SO3)
    (hB : Bᵀ * R + Rᵀ * B = 0) {τ : ℝ²} (hne : B ≠ 0 ∨ τ ≠ 0) :
    ∃ m : ℝ², ∀ i, (∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫) → 0 < ⟪m, τ + sh B (v i)⟫ := by
  by_cases hB0 : B = 0
  · have hτ : τ ≠ 0 := hne.resolve_left (fun h => h hB0)
    refine ⟨τ, fun i _ => ?_⟩
    have : sh B (v i) = 0 := by
      rw [hB0]; ext k; fin_cases k <;> simp [sh_eq]
    rw [this, add_zero]
    exact real_inner_self_pos.mpr hτ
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
  have hω : (!₂[A 2 1, A 0 2, A 1 0] : ℝ³) ≠ 0 := by
    intro h0
    have e0 : A 2 1 = 0 := by simpa using congrArg (fun x : ℝ³ => x 0) h0
    have e1 : A 0 2 = 0 := by simpa using congrArg (fun x : ℝ³ => x 1) h0
    have e2 : A 1 0 = 0 := by simpa using congrArg (fun x : ℝ³ => x 2) h0
    apply hB0
    have : A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [hBA, this, Matrix.mul_zero]
  have hcross : ∀ x : ℝ³, MinimalityExtra.cross !₂[A 2 1, A 0 2, A 1 0] x = A.toEuclideanLin x := by
    intro x
    ext i
    rw [tel_apply]
    fin_cases i <;> simp [MinimalityExtra.cross]
    · linear_combination (-(x 0) / 2) * h00 - x 1 * h01
    · linear_combination (-(x 1) / 2) * h11 - x 2 * h12
    · linear_combination (-(x 2) / 2) * h22 - x 0 * h02
  obtain ⟨n, hn, H⟩ := h _ (Rᵀ.toEuclideanLin (!₂[τ 0, τ 1, 0] : ℝ³)) hω
  have hn2 : (R.toEuclideanLin n) 2 = 0 := by
    rw [view, inner_transpose, inner3] at hn; simpa using hn
  have hin : ∀ x, ⟪proj_xy (R.toEuclideanLin n), sh R x⟫ = ⟪n, x⟫ := by
    intro x
    rw [sh, inner_proj hn2, ← inner_transpose, ← MinimalityExtra.tel_mul, hRR]; simp
  refine ⟨proj_xy (R.toEuclideanLin n), fun i hi => ?_⟩
  have h1 := H i (fun j => by have := hi j; rwa [hin, hin] at this)
  have h2 : τ + sh B (v i) = proj_xy ((!₂[τ 0, τ 1, 0] : ℝ³) + B.toEuclideanLin (v i)) := by
    ext k; fin_cases k <;> simp [sh, proj_xy]
  rw [h2, inner_proj hn2, ← inner_transpose, map_add, ← MinimalityExtra.tel_mul, ← hA, add_comm,
    ← hcross]
  exact h1

/-- If `v` is rigid at the view of `R`, then it is not a limit of passages whose two rotations both tend to
`R`. -/
theorem RigidAt.no_limit [Finite ι] [Nonempty ι] {v : ι → ℝ³} {R : M₃} (h : RigidAt v (view R)) (hR : R ∈ SO3)
    {w : ℕ → ι → ℝ³} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (lR₀ : Tendsto Ro atTop (𝓝 R)) (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
    (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0))
    (hp : ∀ k, Pass (w k) (Ri k) (o k) (Ro k)) : False := by
  -- the normalized motion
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
  have hEin : ∀ k (m : ℝ²), m ≠ 0 → ∃ i, (∀ j, ⟪m, sh (Ro k) (w k j)⟫ ≤ ⟪m, sh (Ro k) (w k i)⟫) ∧
      ⟪m, (E k).2 + sh (E k).1 (w k i)⟫ < 0 := by
    intro k m hm
    obtain ⟨i, hi, hlt⟩ := (hp k).exists_extreme_inward hm
    refine ⟨i, hi, ?_⟩
    have : (E k).2 + sh (E k).1 (w k i) = ‖D k‖⁻¹ • (o k + sh (Ri k - Ro k) (w k i)) := by
      rw [smul_add, ← sh_smul]; rfl
    rw [this, inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hD k)) hlt
  have hanti : ∀ k, (E k).1ᵀ * Ro k + (Ro k)ᵀ * (E k).1 = -((E k).1ᵀ * (Ri k - Ro k)) := by
    intro k
    have e1 : (E k).1 = ‖D k‖⁻¹ • (Ri k - Ro k) := rfl
    have e2 : (Ri k - Ro k)ᵀ * Ro k + (Ro k)ᵀ * (Ri k - Ro k)
        = -((Ri k - Ro k)ᵀ * (Ri k - Ro k)) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
        transpose_mul_self_of_mem (hRi k), transpose_mul_self_of_mem (hRo k)]
      abel
    rw [e1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, e2,
      smul_neg]
  -- the limit motion
  obtain ⟨⟨B, τ⟩, hBτ, φ, hφ, lE⟩ := (isCompact_sphere (0 : M₃ × ℝ²) 1).tendsto_subseq hE
  have hφ' := hφ.tendsto_atTop
  have lB : Tendsto (fun k => (E (φ k)).1) atTop (𝓝 B) := (continuous_fst.tendsto _).comp lE
  have lτ : Tendsto (fun k => (E (φ k)).2) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lE
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := lR₀.comp hφ'
  have lw : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) := fun i => (hw i).comp hφ'
  have lBt : Tendsto (fun k => (E (φ k)).1ᵀ) atTop (𝓝 Bᵀ) :=
    ((continuous_id.matrix_transpose).tendsto B).comp lB
  have lRt : Tendsto (fun k => (Ro (φ k))ᵀ) atTop (𝓝 Rᵀ) :=
    ((continuous_id.matrix_transpose).tendsto R).comp lR
  have hB : Bᵀ * R + Rᵀ * B = 0 := by
    have l1 := (lBt.mul lR).add (lRt.mul lB)
    have l2 := (lBt.mul (hd.comp hφ')).neg
    rw [mul_zero, neg_zero] at l2
    exact tendsto_nhds_unique l1 (l2.congr fun k => (hanti (φ k)).symm)
  have hne : B ≠ 0 ∨ τ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2, mem_sphere_zero_iff_norm] at hBτ
    simp at hBτ
  obtain ⟨m, hm⟩ := h.exists_outward hR hB hne
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := hm (Classical.arbitrary ι) (fun j => by simp)
    simp at this
  have hev : ∀ᶠ k in atTop, ∀ i, ¬ ((∀ j, ⟪m, sh (Ro (φ k)) (w (φ k) j)⟫ ≤
      ⟪m, sh (Ro (φ k)) (w (φ k) i)⟫) ∧ ⟪m, (E (φ k)).2 + sh (E (φ k)).1 (w (φ k) i)⟫ < 0) := by
    rw [eventually_all]
    intro i
    by_cases hi : ∀ j, ⟪m, sh R (v j)⟫ ≤ ⟪m, sh R (v i)⟫
    · have l : Tendsto (fun k => ⟪m, (E (φ k)).2 + sh (E (φ k)).1 (w (φ k) i)⟫) atTop
          (𝓝 ⟪m, τ + sh B (v i)⟫) := tendsto_const_nhds.inner (lτ.add (tendsto_sh lB (lw i)))
      filter_upwards [l.eventually (lt_mem_nhds (hm i hi))] with k hk h2
      exact lt_asymm hk h2.2
    · push Not at hi
      obtain ⟨j, hj⟩ := hi
      have l : ∀ i, Tendsto (fun k => ⟪m, sh (Ro (φ k)) (w (φ k) i)⟫) atTop (𝓝 ⟪m, sh R (v i)⟫) :=
        fun i => tendsto_const_nhds.inner (tendsto_sh lR (lw i))
      filter_upwards [(l i).eventually_lt (l j) hj] with k hk h2
      exact absurd (h2.1 j) (not_le.mpr hk)
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨i, hi⟩ := hEin (φ k) m hm0
  exact hk i hi


/-- **First-order rigidity at a closed set of views is stable.** Let `v` be rigid to first order at all views in the
closed set `C`. Then there is `δ > 0` such that no family `w` within `δ` of `v` has a passage whose outer view is
within `δ` of `C` and whose rotations differ by less than `δ` in each entry. -/
theorem exists_radius_at_views [Finite ι] [Nonempty ι] {v : ι → ℝ³} {C : Set ℝ³} (hC : IsClosed C)
    (h : ∀ u ∈ C, RigidAt v u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < δ) →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, (∃ u ∈ C, ‖view Ro - u‖ < δ) →
        (∀ i j, |(Ri - Ro) i j| < δ) → ∀ o, ¬ Pass w Ri o Ro := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < 1 / ((k : ℝ) + 1)) ∧
      ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, (∃ u ∈ C, ‖view Ro - u‖ < 1 / ((k : ℝ) + 1)) ∧
        (∀ i j, |(Ri - Ro) i j| < 1 / ((k : ℝ) + 1)) ∧ ∃ o, Pass w Ri o Ro := by
    intro k
    by_contra hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun w hw Ri hRi Ro hRo hu hd o hp =>
      hk ⟨w, hw, Ri, hRi, Ro, hRo, hu, hd, o, hp⟩⟩
  choose w hw Ri hRi Ro hRo hu hd o hp using key
  choose u huC hu using hu
  have l0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, hR, φ, hφ, lR⟩ := isCompact_SO3.tendsto_subseq hRo
  have hφ' := hφ.tendsto_atTop
  have hview : Continuous view := by
    have : view = fun R : M₃ => (!₂[R 2 0, R 2 1, R 2 2] : ℝ³) := by
      funext R; ext i; rw [view, tel_apply]; fin_cases i <;> simp
    rw [this]; fun_prop
  have lu : Tendsto (fun k => u (φ k)) atTop (𝓝 (view R)) := by
    have l1 : Tendsto (fun k => view (Ro (φ k)) - u (φ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hu (φ k)).le) (l0.comp hφ')
    simpa using ((hview.tendsto R).comp lR).sub l1
  have hRC : view R ∈ C := hC.mem_of_tendsto lu (Eventually.of_forall fun k => huC (φ k))
  refine (h _ hRC).no_limit hR lR (fun i => ?_) (fun k => hRi (φ k)) (fun k => hRo (φ k)) ?_ fun k => hp (φ k)
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hw (φ k) i).le) (l0.comp hφ'))
  · exact squeeze_zero_norm (fun k => ((Matrix.norm_lt_iff Nat.one_div_pos_of_nat).mpr (hd (φ k))).le)
      (l0.comp hφ')

/-- Rigidity at every view is rigidity to first order. -/
theorem rigid_iff {v : ι → ℝ³} : Rigid v ↔ ∀ u, u ≠ 0 → RigidAt v u :=
  ⟨fun h u hu ω τ hω => h u ω τ hu hω, fun h u ω τ hu hω => h u hu ω τ hω⟩

end Robust
