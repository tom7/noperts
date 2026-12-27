module

public import MinimalityExtra
public import MinimalityExtra.RigidAtView
import MinimalityExtra.PassageSymmetry
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Limit motions at one view

Suppose that a solid has passages whose outer views tend to `u₀` and whose relative rotations `G k` tend to the identity. In the coordinates of the
solid the inner copy is moved by `x ↦ G x + t`. Divide `(G - 1, t)` by its norm `η`. Along a subsequence the quotients `(E, s)` tend to a motion
`(B, τ) ≠ 0` (`exists_limitMotion`), and `B` is antisymmetric. The structure `LimitMotion` keeps the sequence together with the limit, because at some views
the limit alone gives no contradiction. The second-order term is exact: `E + Eᵀ = -η E Eᵀ`.

A vertex of the shadow along `u₀` does not move outward in the limit, in any direction in which it is extreme, also if other points are extreme in the
same direction (`LimitMotion.limit_row'`). For this nothing has to be known about the outlines of the shadows along the way.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {ι : Type*}

/-- In each direction `n` of the screen orthogonal to `u`, some point of the solid is higher than every point of the copy moved by `x ↦ G x + t`. -/
def BodyPass (v : ι → ℝ³) (u : ℝ³) (G : M₃) (t : ℝ³) : Prop :=
  ∀ n : ℝ³, ⟪n, u⟫ = 0 → n ≠ 0 → ∀ i, ∃ j, ⟪n, G.toEuclideanLin (v i) + t⟫ < ⟪n, v j⟫

/-- Passages with outer views tending to `u₀`, and the limit `(B, τ)` of the normalized motions. -/
structure LimitMotion (v : ι → ℝ³) (u₀ : ℝ³) where
  u : ℕ → ℝ³
  E : ℕ → M₃
  s : ℕ → ℝ³
  η : ℕ → ℝ
  B : M₃
  τ : ℝ³
  hη : ∀ k, 0 < η k
  lu : Tendsto u atTop (𝓝 u₀)
  lE : Tendsto E atTop (𝓝 B)
  ls : Tendsto s atTop (𝓝 τ)
  lG : Tendsto (fun k => η k • E k) atTop (𝓝 0)
  hE : ∀ k, E k + (E k)ᵀ = -(η k • (E k * (E k)ᵀ))
  hB : B + Bᵀ = 0
  hτ : ⟪τ, u₀⟫ = 0
  hne : B ≠ 0 ∨ τ ≠ 0
  hP : ∀ k, BodyPass v (u k) (1 + η k • E k) (η k • s k)

theorem tel_one_add (r : ℝ) (E : M₃) (x : ℝ³) : (1 + r • E).toEuclideanLin x = x + r • E.toEuclideanLin x := by
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, tel_apply]; fin_cases i <;> simp <;> ring

/-- The identity is not a passage. -/
theorem BodyPass.ne_one [Finite ι] [Nonempty ι] {v : ι → ℝ³} {u : ℝ³} {G : M₃} {t : ℝ³} (h : BodyPass v u G t) : ¬ (G - 1 = 0 ∧ t = 0) := by
  rintro ⟨h1, rfl⟩
  obtain rfl : G = 1 := sub_eq_zero.1 h1
  obtain ⟨n, n1, n2⟩ : ∃ n : ℝ³, ⟪n, u⟫ = 0 ∧ n ≠ 0 := by
    by_cases h0 : u 0 = 0
    · refine ⟨!₂[1, 0, 0], by rw [inner3]; simp [h0], fun h => ?_⟩
      simpa using congrArg (fun x : ℝ³ => x 0) h
    · refine ⟨!₂[-u 1, u 0, 0], by rw [inner3]; simp; ring, fun h => h0 ?_⟩
      simpa using congrArg (fun x : ℝ³ => x 1) h
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪n, v j⟫
  obtain ⟨j, hj⟩ := h n n1 n2 i
  have e : (1 : M₃).toEuclideanLin (v i) = v i := by simp
  rw [e, add_zero] at hj
  exact absurd (hi j) (not_le.2 hj)

/-- Passages with views tending to `u₀` and rotations tending to the identity have a limit motion. -/
theorem exists_limitMotion [Finite ι] [Nonempty ι] {v : ι → ℝ³} {u : ℕ → ℝ³} {u₀ : ℝ³} {G : ℕ → M₃} {t : ℕ → ℝ³}
    (lu : Tendsto u atTop (𝓝 u₀)) (hG : ∀ k, G k * (G k)ᵀ = 1) (lG : Tendsto G atTop (𝓝 1)) (ht : ∀ k, ⟪t k, u k⟫ = 0)
    (hP : ∀ k, BodyPass v (u k) (G k) (t k)) : Nonempty (LimitMotion v u₀) := by
  let D : ℕ → M₃ × ℝ³ := fun k => (G k - 1, t k)
  have hD : ∀ k, 0 < ‖D k‖ := by
    intro k
    rw [norm_pos_iff]
    intro h0
    exact (hP k).ne_one ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  let F : ℕ → M₃ × ℝ³ := fun k => ‖D k‖⁻¹ • D k
  have hF : ∀ k, F k ∈ Metric.sphere (0 : M₃ × ℝ³) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hD k).ne']
  have e1 : ∀ k, ‖D k‖ • (F k).1 = G k - 1 := by
    intro k
    change ‖D k‖ • (‖D k‖⁻¹ • (G k - 1)) = _
    rw [smul_smul, mul_inv_cancel₀ (hD k).ne', one_smul]
  have e2 : ∀ k, ‖D k‖ • (F k).2 = t k := by
    intro k
    change ‖D k‖ • (‖D k‖⁻¹ • t k) = _
    rw [smul_smul, mul_inv_cancel₀ (hD k).ne', one_smul]
  have hanti : ∀ k, (F k).1 + ((F k).1)ᵀ = -(‖D k‖ • ((F k).1 * ((F k).1)ᵀ)) := by
    intro k
    have h1 : G k = 1 + ‖D k‖ • (F k).1 := by rw [e1]; abel
    have h2 := hG k
    rw [h1, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one] at h2
    have h3 : ‖D k‖ • ((F k).1 + ((F k).1)ᵀ + ‖D k‖ • ((F k).1 * ((F k).1)ᵀ)) = 0 := by
      ext i j
      have h4 := congrFun (congrFun h2 i) j
      simp only [Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h4 ⊢
      linear_combination h4
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h3).resolve_left (hD k).ne')
  obtain ⟨⟨B, τ⟩, hBτ, φ, hφ, lF⟩ := (isCompact_sphere (0 : M₃ × ℝ³) 1).tendsto_subseq hF
  have hφ' := hφ.tendsto_atTop
  have lB : Tendsto (fun k => (F (φ k)).1) atTop (𝓝 B) := (continuous_fst.tendsto _).comp lF
  have lτ : Tendsto (fun k => (F (φ k)).2) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lF
  have lBt : Tendsto (fun k => ((F (φ k)).1)ᵀ) atTop (𝓝 Bᵀ) := ((continuous_id.matrix_transpose).tendsto B).comp lB
  have l0 : Tendsto (fun k => ‖D (φ k)‖ • (F (φ k)).1) atTop (𝓝 0) := by
    simp only [e1]
    simpa using (lG.comp hφ').sub_const 1
  refine ⟨⟨fun k => u (φ k), fun k => (F (φ k)).1, fun k => (F (φ k)).2, fun k => ‖D (φ k)‖, B, τ, fun k => hD _, lu.comp hφ', lB, lτ, l0,
    fun k => hanti _, ?_, ?_, ?_, fun k => ?_⟩⟩
  · have l1 := (l0.mul lBt).neg
    rw [zero_mul, neg_zero] at l1
    exact tendsto_nhds_unique (lB.add lBt) (l1.congr fun k => by rw [hanti, Matrix.smul_mul])
  · have l1 := lτ.inner (𝕜 := ℝ) (lu.comp hφ')
    refine tendsto_nhds_unique l1 (tendsto_const_nhds.congr fun k => ?_)
    have h1 := ht (φ k)
    rw [← e2, real_inner_smul_left] at h1
    exact ((mul_eq_zero.1 h1).resolve_left (hD _).ne').symm
  · by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2, mem_sphere_zero_iff_norm] at hBτ
    simp at hBτ
  · have h1 : 1 + ‖D (φ k)‖ • (F (φ k)).1 = G (φ k) := by rw [e1]; abel
    rw [h1, e2]; exact hP _

namespace LimitMotion

variable {v : ι → ℝ³} {u₀ : ℝ³} (M : LimitMotion v u₀)

/-- No point moves beyond the highest point in a direction of the screen. -/
theorem row (k : ℕ) {n : ℝ³} (hn : ⟪n, M.u k⟫ = 0) {i₀ : ι} (hi : ∀ j, ⟪n, v j⟫ ≤ ⟪n, v i₀⟫) (hj : ∃ j, ⟪n, v j⟫ < ⟪n, v i₀⟫) (i : ι) :
    ⟪n, v i⟫ + M.η k * ⟪n, (M.E k).toEuclideanLin (v i) + M.s k⟫ < ⟪n, v i₀⟫ := by
  have h0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hj
    simp at hj
  obtain ⟨j, h⟩ := M.hP k n hn h0 i
  rw [tel_one_add, add_assoc, ← smul_add, inner_add_right, real_inner_smul_right] at h
  exact h.trans_le (hi j)

theorem tendsto_vel {n : ℕ → ℝ³} {n₀ : ℝ³} (hn : Tendsto n atTop (𝓝 n₀)) (x : ℝ³) :
    Tendsto (fun k => ⟪n k, (M.E k).toEuclideanLin x + M.s k⟫) atTop (𝓝 ⟪n₀, M.B.toEuclideanLin x + M.τ⟫) := by
  have c : Continuous fun E : M₃ => E.toEuclideanLin x := by
    have : (fun E : M₃ => E.toEuclideanLin x) = fun E : M₃ =>
        (!₂[E 0 0 * x 0 + E 0 1 * x 1 + E 0 2 * x 2, E 1 0 * x 0 + E 1 1 * x 1 + E 1 2 * x 2, E 2 0 * x 0 + E 2 1 * x 1 + E 2 2 * x 2] : ℝ³) := by
      funext E; ext i; rw [tel_apply]; fin_cases i <;> simp
    rw [this]; fun_prop
  exact hn.inner (((c.tendsto _).comp M.lE).add M.ls)

/-- If a point is extreme again and again, in directions with the limit `n₀`, then it does not move outward along `n₀` in the limit. -/
theorem limit_row_freq {n : ℕ → ℝ³} {n₀ : ℝ³} (hn : Tendsto n atTop (𝓝 n₀)) {i : ι}
    (h : ∃ᶠ k in atTop, ⟪n k, M.u k⟫ = 0 ∧ (∀ j, ⟪n k, v j⟫ ≤ ⟪n k, v i⟫) ∧ ∃ j, ⟪n k, v j⟫ < ⟪n k, v i⟫) :
    ⟪n₀, M.B.toEuclideanLin (v i) + M.τ⟫ ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨k, ⟨h1, h2, h3⟩, h4⟩ := (h.and_eventually ((M.tendsto_vel hn (v i)).eventually (lt_mem_nhds hc))).exists
  have := M.row k h1 h2 h3 i
  linarith only [this, mul_pos (M.hη k) h4]

theorem inner_cross_self (d u : ℝ³) : ⟪cross d u, u⟫ = 0 := by simp only [inner3]; simp [cross]; ring

theorem tendsto_cross (d : ℝ³) : Tendsto (fun k => cross d (M.u k)) atTop (𝓝 (cross d u₀)) := by
  have c : Continuous fun u : ℝ³ => cross d u := by unfold cross; fun_prop
  exact (c.tendsto _).comp M.lu

theorem eventually_lt (d x y : ℝ³) (h : ⟪cross d u₀, x⟫ < ⟪cross d u₀, y⟫) : ∀ᶠ k in atTop, ⟪cross d (M.u k), x⟫ < ⟪cross d (M.u k), y⟫ :=
  ((M.tendsto_cross d).inner tendsto_const_nhds).eventually_lt ((M.tendsto_cross d).inner tendsto_const_nhds) h

/-- A point that is the only extreme one does not move outward in the limit. -/
theorem limit_row [Finite ι] [Nontrivial ι] {d : ℝ³} {i : ι} (h : ∀ j, j ≠ i → ⟪cross d u₀, v j⟫ < ⟪cross d u₀, v i⟫) :
    ⟪cross d u₀, M.B.toEuclideanLin (v i) + M.τ⟫ ≤ 0 := by
  refine M.limit_row_freq (M.tendsto_cross d) (Eventually.frequently ?_)
  have h1 : ∀ᶠ k in atTop, ∀ j, j ≠ i → ⟪cross d (M.u k), v j⟫ < ⟪cross d (M.u k), v i⟫ := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (M.eventually_lt d _ _ (h j hj)).mono fun _ h _ => h
  filter_upwards [h1] with k hk
  refine ⟨inner_cross_self _ _, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj]
    · exact (hk j hj).le
  · obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hk j hj⟩

/-- A vertex of the shadow along `u₀` does not move outward in the limit, in every direction in which it is extreme. -/
theorem limit_row' [Finite ι] [Nontrivial ι] {d e : ℝ³} {i : ι} (h : ∀ j, ⟪cross d u₀, v j⟫ ≤ ⟪cross d u₀, v i⟫)
    (h' : ∀ j, j ≠ i → ⟪cross e u₀, v j⟫ < ⟪cross e u₀, v i⟫) : ⟪cross d u₀, M.B.toEuclideanLin (v i) + M.τ⟫ ≤ 0 := by
  have add : ∀ (ε : ℝ) (x : ℝ³), ⟪cross (d + ε • e) u₀, x⟫ = ⟪cross d u₀, x⟫ + ε * ⟪cross e u₀, x⟫ := by
    intro ε x; simp only [inner3]; simp [cross]; ring
  have key : ∀ ε : ℝ, 0 < ε → ⟪cross d u₀, M.B.toEuclideanLin (v i) + M.τ⟫ + ε * ⟪cross e u₀, M.B.toEuclideanLin (v i) + M.τ⟫ ≤ 0 := by
    intro ε hε
    rw [← add]
    refine M.limit_row fun j hj => ?_
    rw [add, add]
    have := mul_lt_mul_of_pos_left (h' j hj) hε
    linarith [h j]
  generalize ⟪cross d u₀, M.B.toEuclideanLin (v i) + M.τ⟫ = X at key ⊢
  generalize ⟪cross e u₀, M.B.toEuclideanLin (v i) + M.τ⟫ = Y at key
  by_contra hc
  push Not at hc
  have h1 := key (X / (2 * (|Y| + 1))) (by positivity)
  have h2 : X / (2 * (|Y| + 1)) * (|Y| + 1) = X / 2 := by field_simp
  have h3 : 0 < X / (2 * (|Y| + 1)) := by positivity
  nlinarith [neg_abs_le Y, abs_nonneg Y]

end LimitMotion

/-- A passage in the coordinates of the solid. -/
theorem Pass.bodyPass {v : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (hRo : Roᵀ * Ro = 1) (h : Pass v Ri o Ro) :
    BodyPass v (view Ro) (Roᵀ * Ri) (Roᵀ.toEuclideanLin !₂[o 0, o 1, 0]) := by
  intro n hn h0 i
  have hn2 : (Ro.toEuclideanLin n) 2 = 0 := by
    rw [view, inner_transpose, inner3] at hn; simpa using hn
  have back : Roᵀ.toEuclideanLin (Ro.toEuclideanLin n) = n := by rw [← MinimalityExtra.tel_mul, hRo]; simp
  have hm : proj_xy (Ro.toEuclideanLin n) ≠ 0 := by
    intro hz
    apply h0
    have : Ro.toEuclideanLin n = 0 := by
      ext k
      fin_cases k
      · simpa [proj_xy] using congrArg (fun x : ℝ² => x 0) hz
      · simpa [proj_xy] using congrArg (fun x : ℝ² => x 1) hz
      · simpa using hn2
    rw [← back, this, map_zero]
  obtain ⟨j, hj⟩ := h _ hm i
  refine ⟨j, ?_⟩
  have e : ∀ M : M₃, ∀ x, ⟪n, (Roᵀ * M).toEuclideanLin x⟫ = ⟪proj_xy (Ro.toEuclideanLin n), sh M x⟫ := by
    intro M x
    rw [sh, inner_proj hn2, MinimalityExtra.tel_mul, inner_transpose]
  have e1 : ⟪n, v j⟫ = ⟪proj_xy (Ro.toEuclideanLin n), sh Ro (v j)⟫ := by rw [← e, hRo]; simp
  have e2 : ⟪n, Roᵀ.toEuclideanLin !₂[o 0, o 1, 0]⟫ = ⟪proj_xy (Ro.toEuclideanLin n), o⟫ := by
    have : o = proj_xy !₂[o 0, o 1, 0] := by ext k; fin_cases k <;> simp [proj_xy]
    rw [inner_transpose]; conv_rhs => rw [this]
    rw [inner_proj hn2]
  rw [inner_add_right, e, e1, e2, add_comm, ← inner_add_right]
  exact hj

/-- A symmetry `G` of the solid carries a passage to a passage. The length of the view does not matter. -/
theorem BodyPass.map {v : ι → ℝ³} {u t : ℝ³} {M : M₃} (h : BodyPass v u M t) {G : M₃} (hG : Gᵀ * G = 1) {σ : ι → ι} (hσ : σ.Surjective)
    (hv : ∀ i, v (σ i) = G.toEuclideanLin (v i)) {c : ℝ} (hc : c ≠ 0) :
    BodyPass v (c • Gᵀ.toEuclideanLin u) (Gᵀ * M * G) (Gᵀ.toEuclideanLin t) := by
  intro n hn h0 i
  have h1 : ⟪G.toEuclideanLin n, u⟫ = 0 := by
    rw [real_inner_smul_right, inner_transpose] at hn
    exact (mul_eq_zero.1 hn).resolve_left hc
  have h2 : G.toEuclideanLin n ≠ 0 := by
    intro hz
    apply h0
    have : Gᵀ.toEuclideanLin (G.toEuclideanLin n) = n := by rw [← MinimalityExtra.tel_mul, hG]; simp
    rw [← this, hz, map_zero]
  obtain ⟨j, hj⟩ := h _ h1 h2 (σ i)
  obtain ⟨j, rfl⟩ := hσ j
  refine ⟨j, ?_⟩
  have e1 : ⟪n, v j⟫ = ⟪G.toEuclideanLin n, v (σ j)⟫ := by rw [hv, ← inner_transpose, ← MinimalityExtra.tel_mul, hG]; simp
  have e2 : ⟪n, (Gᵀ * M * G).toEuclideanLin (v i) + Gᵀ.toEuclideanLin t⟫ = ⟪G.toEuclideanLin n, M.toEuclideanLin (v (σ i)) + t⟫ := by
    rw [hv, MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← map_add, inner_transpose]
  rw [e1, e2]
  exact hj

/-- Passages that tend to a pose with equal rotations give a limit motion. If a symmetry of the solid carries `w` to a multiple of the limit view, there is
one at `w`. -/
theorem exists_limitMotion_of_pass [Finite ι] [Nonempty ι] {v : ι → ℝ³} {R : M₃} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3)
    (hRo : ∀ k, Ro k ∈ SO3) (lR : Tendsto Ro atTop (𝓝 R)) (ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0)) (hp : ∀ k, Pass v (Ri k) (o k) (Ro k))
    {G : M₃} (hG : Gᵀ * G = 1) {σ : ι → ι} (hσ : σ.Surjective) (hv : ∀ i, v (σ i) = G.toEuclideanLin (v i)) {c : ℝ} (hc : c ≠ 0) {w : ℝ³}
    (hw : view R = c • G.toEuclideanLin w) : Nonempty (LimitMotion v w) := by
  have oo : ∀ k, Ro k * (Ro k)ᵀ = 1 := fun k => mul_transpose_self_of_mem (hRo k)
  have oi : ∀ k, Ri k * (Ri k)ᵀ = 1 := fun k => mul_transpose_self_of_mem (hRi k)
  have oo' : ∀ k, (Ro k)ᵀ * Ro k = 1 := fun k => mul_eq_one_comm.mp (oo k)
  have hG' : G * Gᵀ = 1 := mul_eq_one_comm.mp hG
  have ct : ∀ A : M₃, Continuous fun x : ℝ³ => A.toEuclideanLin x := fun A => LinearMap.continuous_of_finiteDimensional _
  have lT : Tendsto (fun k => (Ro k)ᵀ) atTop (𝓝 Rᵀ) := (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp lR
  have lv : Tendsto (fun k => view (Ro k)) atTop (𝓝 (view R)) := by
    have e : ∀ M : M₃, view M = !₂[M 2 0, M 2 1, M 2 2] := by
      intro M; ext i; rw [view, tel_apply]; fin_cases i <;> simp
    have cv : Continuous fun M : M₃ => view M := by
      simp only [e]; fun_prop
    exact (cv.tendsto _).comp lR
  refine exists_limitMotion (u := fun k => c⁻¹ • Gᵀ.toEuclideanLin (view (Ro k))) (G := fun k => Gᵀ * ((Ro k)ᵀ * Ri k) * G)
    (t := fun k => Gᵀ.toEuclideanLin ((Ro k)ᵀ.toEuclideanLin !₂[o k 0, o k 1, 0])) ?_ (fun k => ?_) ?_ (fun k => ?_)
    fun k => ((hp k).bodyPass (oo' k)).map hG hσ hv (inv_ne_zero hc)
  · have h1 := (((ct Gᵀ).tendsto _).comp lv).const_smul c⁻¹
    have h2 : c⁻¹ • Gᵀ.toEuclideanLin (view R) = w := by
      rw [hw, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← MinimalityExtra.tel_mul, hG]; simp
    rwa [h2] at h1
  · have h1 : ((Ro k)ᵀ * Ri k) * ((Ro k)ᵀ * Ri k)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Ri k), oi, Matrix.one_mul, oo']
    generalize (Ro k)ᵀ * Ri k = A at h1 ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Gᵀ * A * G * (Gᵀ * (Aᵀ * G)) = Gᵀ * A * (G * Gᵀ) * (Aᵀ * G) := by simp only [Matrix.mul_assoc]
      _ = Gᵀ * (A * Aᵀ) * G := by rw [hG', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hG]
  · have h1 : Tendsto (fun k => (Ro k)ᵀ * (Ri k - Ro k)) atTop (𝓝 (Rᵀ * 0)) := lT.mul ld
    have h2 : Tendsto (fun k => 1 + (Ro k)ᵀ * (Ri k - Ro k)) atTop (𝓝 (1 + Rᵀ * 0)) := h1.const_add 1
    have h3 : Tendsto (fun k => Gᵀ * (1 + (Ro k)ᵀ * (Ri k - Ro k)) * G) atTop (𝓝 (Gᵀ * (1 + Rᵀ * 0) * G)) :=
      (h2.const_mul Gᵀ).mul_const G
    have h4 : Gᵀ * (1 + Rᵀ * 0) * G = 1 := by rw [Matrix.mul_zero, add_zero, Matrix.mul_one, hG]
    rw [h4] at h3
    refine h3.congr fun k => ?_
    rw [Matrix.mul_sub, oo', add_sub_cancel]
  · have e : ∀ A : M₃, A * Aᵀ = 1 → ∀ x y : ℝ³, ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin y⟫ = ⟪x, y⟫ := by
      intro A hA x y
      rw [inner_transpose, ← MinimalityExtra.tel_mul, hA]; simp
    rw [real_inner_smul_right, e _ hG', view, e _ (oo k), inner3]; simp

end Robust
