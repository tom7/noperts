module

public import MinimalityExtra
public import MinimalityExtra.SymmetryLimit
import MinimalityExtra.PassageSymmetry
import MinimalityExtra.RupertStable
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A criterion for robust Noperts

Suppose that families `w k → v` are Rupert, with inner and outer rotations `Ri k`, `Ro k` and offsets
`o k`.  Along a subsequence the poses converge, and in the limit the inner shadow of `v` lies in the
closed outer shadow.  By hypothesis the limit pose has `Ri = Ro`.

Divide the pair `(Ri k - Ro k, o k)` by its norm.  The quotients have a limit `(B, τ) ≠ 0`, and
`Roᵀ B` is antisymmetric, so `B` and `τ` describe a first-order motion.  A vertex of `w k` that is
extreme in the screen direction `m` moves inward along `m`, for each `k` (`exists_extreme_inward`).  If
all vertices of `v` that are extreme along `m` move strictly outward, this is false for large `k`
(`no_limit`).  No bound on the rate of convergence is needed, also at views where the outline changes.

For a centrally symmetric `v` the limit pose can also be the half-turn about the viewing direction.  Then
the same argument applies to the differences `w k i - w k j`, whose limit is `v` doubled.

If the limit pose has `Ri = Ro * h` with a rotation `h` and every `w k` is symmetric under `h`, the inner
copies can be turned back by `h` without changing their shadows (`Pass.turn_back`), and the limit pose
becomes `Ri = Ro`.  This gives Noperts that are robust under all small moves that keep the rotations.
-/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## Coordinates -/

/-- The first two coordinates of `M x`. -/
noncomputable def sh (M : M₃) (x : ℝ³) : ℝ² := proj_xy (M.toEuclideanLin x)

theorem tel_apply (M : M₃) (x : ℝ³) (i : Fin 3) :
    M.toEuclideanLin x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem sh_eq (M : M₃) (x : ℝ³) :
    sh M x = !₂[M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2, M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2] := by
  simp only [sh, proj_xy, tel_apply]

theorem continuous_sh : Continuous fun p : M₃ × ℝ³ => sh p.1 p.2 := by
  have h : ∀ i j, Continuous fun p : M₃ × ℝ³ => p.1 i j := fun i j => continuous_fst.matrix_elem i j
  simp only [sh_eq]
  fun_prop

theorem tendsto_sh {A : Type*} {l : Filter A} {M : A → M₃} {x : A → ℝ³} {M₀ : M₃} {x₀ : ℝ³}
    (hM : Tendsto M l (𝓝 M₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => sh (M a) (x a)) l (𝓝 (sh M₀ x₀)) := by
  have h : Tendsto (fun p : M₃ × ℝ³ => sh p.1 p.2) (𝓝 (M₀, x₀)) (𝓝 (sh M₀ x₀)) :=
    continuous_sh.tendsto (M₀, x₀)
  exact Tendsto.comp (g := fun p : M₃ × ℝ³ => sh p.1 p.2) (f := fun a => (M a, x a)) h
    (hM.prodMk_nhds hx)

theorem sh_sub (M N : M₃) (x : ℝ³) : sh (M - N) x = sh M x - sh N x := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

theorem sh_smul (a : ℝ) (M : M₃) (x : ℝ³) : sh (a • M) x = a • sh M x := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

theorem sh_sub_right (M : M₃) (x y : ℝ³) : sh M (x - y) = sh M x - sh M y := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_transpose (M : M₃) (x y : ℝ³) :
    ⟪x, Mᵀ.toEuclideanLin y⟫ = ⟪M.toEuclideanLin x, y⟫ := by
  simp only [inner3, tel_apply, Matrix.transpose_apply]; ring

theorem inner_proj {a : ℝ³} (h : a 2 = 0) (b : ℝ³) : ⟪proj_xy a, proj_xy b⟫ = ⟪a, b⟫ := by
  rw [inner3, h]
  simp [PiLp.inner_apply, Fin.sum_univ_two, proj_xy]; ring

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

theorem isCompact_SO3 : IsCompact (SO3 : Set M₃) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : (SO3 : Set M₃) = {M | Mᵀ * M = 1} ∩ {M | M.det = 1} := by
      ext M
      simp only [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Matrix.mem_orthogonalGroup_iff']
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : M₃)) (r := 1)).subset fun M hM => ?_
    rw [mem_closedBall_zero_iff]
    exact entrywise_sup_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1

theorem transpose_mul_self_of_mem {M : M₃} (hM : M ∈ SO3) : Mᵀ * M = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  simpa [Matrix.star_eq_conjTranspose] using this

/-! ## Passages and first-order motions -/

variable {ι : Type*}

/-- In each screen direction the outer shadow reaches strictly farther than each inner point. -/
def Pass (w : ι → ℝ³) (Ri : M₃) (o : ℝ²) (Ro : M₃) : Prop :=
  ∀ m : ℝ², m ≠ 0 → ∀ i, ∃ j, ⟪m, o + sh Ri (w i)⟫ < ⟪m, sh Ro (w j)⟫

/-- `MinimalityExtra.RigidToFirstOrder` for any index type. -/
def Rigid (v : ι → ℝ³) : Prop :=
  ∀ u ω τ : ℝ³, u ≠ 0 → ω ≠ 0 → ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧
    ∀ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) → 0 < ⟪m, MinimalityExtra.cross ω (v i) + τ⟫

/-- A nonzero infinitesimal motion `(B, τ)` at the pose `R` moves all extreme points outward in some
screen direction. -/
theorem Rigid.exists_outward {v : ι → ℝ³} (h : Rigid v) {R B : M₃} (hR : R ∈ SO3)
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
  have hu : Rᵀ.toEuclideanLin (!₂[0, 0, 1] : ℝ³) ≠ 0 := by
    intro h0
    have h1 : R.toEuclideanLin (Rᵀ.toEuclideanLin (!₂[0, 0, 1] : ℝ³)) = !₂[0, 0, 1] := by
      rw [← MinimalityExtra.tel_mul, hRR']; simp
    rw [h0, map_zero] at h1
    simpa using congrArg (fun x : ℝ³ => x 2) h1
  obtain ⟨n, hn, H⟩ := h _ _ (Rᵀ.toEuclideanLin (!₂[τ 0, τ 1, 0] : ℝ³)) hu hω
  have hn2 : (R.toEuclideanLin n) 2 = 0 := by
    rw [inner_transpose, inner3] at hn; simpa using hn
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

/-- In a passage, some extreme outer point is moved inward by the difference of the two poses. -/
theorem Pass.exists_extreme_inward [Finite ι] [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²}
    (h : Pass w Ri o Ro) {m : ℝ²} (hm : m ≠ 0) :
    ∃ i, (∀ j, ⟪m, sh Ro (w j)⟫ ≤ ⟪m, sh Ro (w i)⟫) ∧ ⟪m, o + sh (Ri - Ro) (w i)⟫ < 0 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪m, sh Ro (w j)⟫
  obtain ⟨j, hj⟩ := h m hm i
  refine ⟨i, hi, ?_⟩
  have := hi j
  rw [inner_add_right] at hj
  rw [sh_sub, inner_add_right, inner_sub_right]
  linarith

/-- A rigid family is not a limit of passages whose two rotations approach each other. -/
theorem Rigid.no_limit [Finite ι] [Nonempty ι] {v : ι → ℝ³} (h : Rigid v) {w : ℕ → ι → ℝ³}
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)))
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
  obtain ⟨⟨⟨B, τ⟩, R⟩, ⟨hBτ, hR⟩, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : M₃ × ℝ²) 1).prod isCompact_SO3).tendsto_subseq
      (x := fun k => (E k, Ro k)) (fun k => ⟨hE k, hRo k⟩)
  have hφ' := hφ.tendsto_atTop
  have lE : Tendsto (fun k => E (φ k)) atTop (𝓝 (B, τ)) := (continuous_fst.tendsto _).comp hlim
  have lB : Tendsto (fun k => (E (φ k)).1) atTop (𝓝 B) := (continuous_fst.tendsto _).comp lE
  have lτ : Tendsto (fun k => (E (φ k)).2) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp lE
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp hlim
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

/-! ## Differences of points -/

/-- The half-turn about the viewing direction. -/
def halfTurn : M₃ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem halfTurn_mem : halfTurn ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [halfTurn, Matrix.det_fin_three]

theorem halfTurn_mul_self : halfTurn * halfTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.mul_apply, Fin.sum_univ_three]

theorem proj_halfTurn (x : ℝ³) : proj_xy (halfTurn.toEuclideanLin x) = -proj_xy x := by
  simp only [proj_xy, tel_apply]
  ext i
  fin_cases i <;> simp [halfTurn]

theorem sh_halfTurn (M : M₃) (x : ℝ³) : sh (halfTurn * M) x = -sh M x := by
  rw [sh, MinimalityExtra.tel_mul, proj_halfTurn, sh]

/-- A passage of `w` gives one of the differences, with the inner copy turned by a half-turn. -/
theorem Pass.sub {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) :
    Pass (fun p : ι × ι => w p.1 - w p.2) (halfTurn * Ri) 0 Ro := by
  rintro m hm ⟨i, j⟩
  obtain ⟨k, hk⟩ := h m hm j
  obtain ⟨l, hl⟩ := h (-m) (neg_ne_zero.mpr hm) i
  refine ⟨(k, l), ?_⟩
  simp only [zero_add, sh_halfTurn, sh_sub_right, inner_neg_right, inner_sub_right, inner_neg_left,
    inner_add_right] at hk hl ⊢
  linarith

/-- The differences of a centrally symmetric rigid family are rigid. -/
theorem Rigid.sub {v : ι → ℝ³} (h : Rigid v) {c : ℝ³} (hc : ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) :
    Rigid (fun p : ι × ι => v p.1 - v p.2) := by
  intro u ω τ hu hω
  obtain ⟨m, hmu, H⟩ := h u ω ((1 / 2 : ℝ) • τ - MinimalityExtra.cross ω c) hu hω
  refine ⟨m, hmu, ?_⟩
  rintro ⟨i, j⟩ hij
  obtain ⟨j', hj'⟩ := hc j
  have hi : ∀ k, ⟪m, v k⟫ ≤ ⟪m, v i⟫ := fun k => by
    have := hij (k, j)
    simp only [inner_sub_right] at this
    linarith
  have hj : ∀ k, ⟪m, v k⟫ ≤ ⟪m, v j'⟫ := fun k => by
    obtain ⟨k', hk'⟩ := hc k
    have := hij (i, k')
    simp only [inner_sub_right] at this
    have e1 := congrArg (fun x => ⟪m, x⟫) hk'
    have e2 := congrArg (fun x => ⟪m, x⟫) hj'
    simp only [inner_sub_right] at e1 e2
    linarith
  have key : MinimalityExtra.cross ω (v i - v j) + τ =
      (MinimalityExtra.cross ω (v i) + ((1 / 2 : ℝ) • τ - MinimalityExtra.cross ω c)) +
      (MinimalityExtra.cross ω (v j') + ((1 / 2 : ℝ) • τ - MinimalityExtra.cross ω c)) := by
    rw [hj']
    ext k; fin_cases k <;> simp [MinimalityExtra.cross] <;> ring
  change 0 < ⟪m, MinimalityExtra.cross ω (v i - v j) + τ⟫
  rw [key, inner_add_right]
  exact add_pos (H i hi) (H j' hj)

/-! ## Symmetric families -/

theorem transpose_mem {M : M₃} (hM : M ∈ SO3) : Mᵀ ∈ SO3 := by
  have h := transpose_mul_self_of_mem hM
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨by simpa [Matrix.star_eq_conjTranspose] using h, ?_⟩
  rw [Matrix.det_transpose]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2

theorem mul_transpose_self_of_mem {M : M₃} (hM : M ∈ SO3) : M * Mᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_self_of_mem hM)

theorem sh_add_right (M : M₃) (x y : ℝ³) : sh M (x + y) = sh M x + sh M y := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

/-- If `x ↦ h x + b` maps the points of `w` to points of `w`, the inner copy may first be turned back
by `h`. -/
theorem Pass.turn_back [Finite ι] {w : ι → ℝ³} {Ri Ro h : M₃} {o : ℝ²} (hp : Pass w Ri o Ro)
    (hh : h ∈ SO3) {b : ℝ³}
    (hb : Set.MapsTo (fun x => h.toEuclideanLin x + b) (Set.range w) (Set.range w)) :
    Pass w (Ri * hᵀ) (o - sh (Ri * hᵀ) b) Ro := by
  have hinj : Function.Injective fun x : ℝ³ => h.toEuclideanLin x + b := by
    intro x y hxy
    have h1 := congrArg hᵀ.toEuclideanLin (add_right_cancel hxy)
    rw [← MinimalityExtra.tel_mul, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hh] at h1
    simpa using h1
  have hsurj := (((Set.finite_range w).injOn_iff_bijOn_of_mapsTo hb).mp hinj.injOn).surjOn
  intro m hm i
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hsurj ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hp m hm k
  refine ⟨j, lt_of_eq_of_lt (congrArg (fun y => ⟪m, y⟫) ?_) hj⟩
  have h2 : sh (Ri * hᵀ) (h.toEuclideanLin (w k)) = sh Ri (w k) := by
    rw [sh, ← MinimalityExtra.tel_mul, Matrix.mul_assoc, transpose_mul_self_of_mem hh, Matrix.mul_one,
      sh]
  rw [← hk, sh_add_right, h2]
  abel

/-! ## Compactness -/

theorem exists_separating [Finite ι] {f : ι → ℝ²} {y : ℝ²} (h : y ∉ convexHull ℝ (Set.range f)) :
    ∃ m : ℝ², ∀ j, ⟪m, f j⟫ < ⟪m, y⟫ := by
  obtain ⟨g, a, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range f))
    ((Set.finite_range f).isCompact_convexHull (𝕜 := ℝ)).isClosed h
  refine ⟨(InnerProductSpace.toDual ℝ ℝ²).symm g, fun j => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact (h1 _ (subset_convexHull ℝ _ ⟨j, rfl⟩)).trans h2

theorem norm_sh_le {R : M₃} (hR : R ∈ SO3) (x : ℝ³) : ‖sh R x‖ ≤ ‖x‖ :=
  (RupertStab.proj_norm _).trans (RupertStab.rot_norm hR x).le

theorem Pass.norm_offset_le [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro)
    (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) {C : ℝ} (hC : ∀ i, ‖w i‖ ≤ C) : ‖o‖ ≤ 2 * C := by
  by_cases ho : o = 0
  · have := (norm_nonneg _).trans (hC (Classical.arbitrary ι))
    rw [ho, norm_zero]; linarith
  obtain ⟨j, hj⟩ := h o ho (Classical.arbitrary ι)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hj
  have h1 := (norm_sh_le hRi (w (Classical.arbitrary ι))).trans (hC _)
  have h2 := (norm_sh_le hRo (w j)).trans (hC _)
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm o (sh Ri (w (Classical.arbitrary ι))))
  have h4 := real_inner_le_norm o (sh Ro (w j))
  have hpos := norm_pos_iff.mpr ho
  have h5 := mul_le_mul_of_nonneg_left h1 hpos.le
  have h6 := mul_le_mul_of_nonneg_left h2 hpos.le
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hpos]

/-- The common form of the criteria: `H` is a set of rotations, and the families `w` are symmetric under
each of them. -/
theorem exists_radius [Fintype ι] [Nonempty ι] {v : ι → ℝ³} (h : Rigid v) {H : Set M₃}
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
      (∀ i, o + sh Ri (v i) ∈ convexHull ℝ (Set.range fun j => sh Ro (v j))) →
        ∃ g ∈ H, Ri = Ro * g ∨
          (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = halfTurn * Ro * g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (∀ g ∈ H, ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w)) →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass w Ri o Ro := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < 1 / ((k : ℝ) + 1)) ∧
      (∀ g ∈ H, ∃ b : ℝ³, Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w)) ∧
      ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass w Ri o Ro := by
    intro k
    by_contra hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun w hw hs Ri hRi Ro hRo o hp =>
      hk ⟨w, hw, hs, Ri, hRi, Ro, hRo, o, hp⟩⟩
  choose w hw hs Ri hRi Ro hRo o hp using key
  have lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (v i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hw k i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hC : ∀ k i, ‖w k i‖ ≤ 1 + ∑ j, ‖v j‖ := by
    intro k i
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 := Finset.single_le_sum (f := fun j => ‖v j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have h3 := norm_le_norm_add_norm_sub' (w k i) (v i)
    have h4 := hw k i
    linarith
  obtain ⟨⟨o₀, A, R⟩, ⟨-, hA, hR⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℝ²) (2 * (1 + ∑ j, ‖v j‖))).prod
      (isCompact_SO3.prod isCompact_SO3)).tendsto_subseq (x := fun k => (o k, Ri k, Ro k))
      (fun k => ⟨mem_closedBall_zero_iff.mpr ((hp k).norm_offset_le (hRi k) (hRo k) (hC k)),
        hRi k, hRo k⟩)
  have lo : Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => (Ri (φ k), Ro (φ k))) atTop (𝓝 (A, R)) :=
    (continuous_snd.tendsto _).comp hlim
  have lA : Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp l2
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp l2
  have lw' : ∀ i, Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) := fun i =>
    (lw i).comp hφ.tendsto_atTop
  have hfits : ∀ i, o₀ + sh A (v i) ∈ convexHull ℝ (Set.range fun j => sh R (v j)) := by
    intro i
    by_contra hi
    obtain ⟨m, hm⟩ := exists_separating hi
    have hm0 : m ≠ 0 := by
      rintro rfl
      simpa using hm (Classical.arbitrary ι)
    have hev : ∀ᶠ k in atTop, ∀ j, ⟪m, sh (Ro (φ k)) (w (φ k) j)⟫ <
        ⟪m, o (φ k) + sh (Ri (φ k)) (w (φ k) i)⟫ := by
      rw [eventually_all]
      intro j
      exact (tendsto_const_nhds.inner (tendsto_sh lR (lw' j))).eventually_lt
        (tendsto_const_nhds.inner (lo.add (tendsto_sh lA (lw' i)))) (hm j)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨j, hj⟩ := hp (φ k) m hm0 i
    exact lt_asymm hj (hk j)
  -- turn the inner copies back by the rotation `g` of the limit pose
  obtain ⟨g, hgH, hg⟩ := hfit A hA R hR o₀ hfits
  have hgS : g ∈ SO3 := by
    rcases hg with hg | ⟨-, hg⟩
    · have : g = Rᵀ * A := by
        rw [hg, ← Matrix.mul_assoc, transpose_mul_self_of_mem hR, Matrix.one_mul]
      rw [this]; exact mul_mem (transpose_mem hR) hA
    · have hTR := mul_mem halfTurn_mem hR
      have : g = (halfTurn * R)ᵀ * A := by
        rw [hg, ← Matrix.mul_assoc, transpose_mul_self_of_mem hTR, Matrix.one_mul]
      rw [this]; exact mul_mem (transpose_mem hTR) hA
  choose b hb using fun k => hs k g hgH
  have hp' := fun k => (hp (φ k)).turn_back hgS (hb (φ k))
  have hRi' : ∀ k, Ri (φ k) * gᵀ ∈ SO3 := fun k => mul_mem (hRi (φ k)) (transpose_mem hgS)
  have lA' : Tendsto (fun k => Ri (φ k) * gᵀ) atTop (𝓝 (A * gᵀ)) := lA.mul tendsto_const_nhds
  rcases hg with rfl | ⟨⟨c, hc⟩, rfl⟩
  · refine h.no_limit lw' hRi' (fun k => hRo (φ k)) ?_ hp'
    have := lA'.sub lR
    rwa [Matrix.mul_assoc, mul_transpose_self_of_mem hgS, Matrix.mul_one, sub_self] at this
  · refine (h.sub hc).no_limit (fun p => (lw' p.1).sub (lw' p.2))
      (fun k => mul_mem halfTurn_mem (hRi' k)) (fun k => hRo (φ k)) ?_ (fun k => (hp' k).sub)
    have := ((tendsto_const_nhds (x := halfTurn)).mul lA').sub lR
    rwa [Matrix.mul_assoc (halfTurn * R), mul_transpose_self_of_mem hgS, Matrix.mul_one,
      ← Matrix.mul_assoc, halfTurn_mul_self, Matrix.one_mul, sub_self] at this

/-- If every pose with a fit is one of the poses of the criteria with `H = {1}`, there is a point. -/
theorem nonempty_of_fit {v : ι → ℝ³}
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
      (∀ i, o + sh Ri (v i) ∈ convexHull ℝ (Set.range fun j => sh Ro (v j))) →
        Ri = Ro ∨ Ri = halfTurn * Ro) : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  have hX : (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : M₃) ∈ SO3 := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]
  rcases hfit 1 (one_mem _) _ hX 0 (fun i => hι.elim i) with h1 | h1
  · have := congrFun (congrFun h1 1) 1
    norm_num at this
  · have := congrFun (congrFun h1 0) 0
    norm_num [halfTurn, Matrix.mul_apply, Fin.sum_univ_three] at this

/-- A pose of `IsRupert` is a passage in the sense of `Pass`. -/
theorem pass_of_subset [Fintype ι] [DecidableEq ℝ³] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²}
    (hsub : { o + proj_xy (Ri.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) } ⊆
      interior { proj_xy (Ro.toEuclideanLin p) | p ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³) }) :
    Pass w Ri o Ro := by
  intro m hm i
  have hi := hsub ⟨w i, subset_convexHull ℝ _ (by simp), rfl⟩
  by_contra hcon
  push Not at hcon
  -- the outer shadow lies in the half-plane below the inner point
  have hle : ∀ p ∈ convexHull ℝ ((Finset.univ.image w : Finset ℝ³) : Set ℝ³),
      ⟪m, RupertStab.gL Ro p⟫ ≤ ⟪m, o + sh Ri (w i)⟫ := by
    intro p hp
    refine convexHull_min (t := {p | ⟪m, RupertStab.gL Ro p⟫ ≤ ⟪m, o + sh Ri (w i)⟫}) ?_ ?_ hp
    · intro x hx
      obtain ⟨j, rfl⟩ : ∃ j, w j = x := by simpa using hx
      exact hcon j
    · exact convex_halfSpace_le ((innerₗ ℝ² m).comp (RupertStab.gL Ro)).isLinear _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
  have hmpos := norm_pos_iff.mpr hm
  have hmem : (o + sh Ri (w i)) + (δ / 2 / ‖m‖) • m ∈ Metric.ball (o + sh Ri (w i)) δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hmpos.ne']
    linarith
  obtain ⟨p, hp, hpe⟩ := interior_subset (hball hmem)
  have h1 := hle p hp
  rw [RupertStab.gL_apply, hpe, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : 0 < δ / 2 / ‖m‖ * ‖m‖ ^ 2 := by positivity
  linarith

/-- A Rupert family has a passage in the sense of `Pass`. -/
theorem exists_pass_of_isRupert [Fintype ι] [DecidableEq ℝ³] {w : ι → ℝ³}
    (h : IsRupert (Finset.univ.image w)) :
    ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass w Ri o Ro := by
  obtain ⟨Ri, hRi, o, Ro, hRo, hsub⟩ := h
  exact ⟨Ri, hRi, Ro, hRo, o, pass_of_subset hsub⟩

/-! ## Stretching along an axis -/

/-- Stretch along `e`. -/
noncomputable def stretch (e : ℝ³) (t : ℝ) (x : ℝ³) : ℝ³ := x + (t * ⟪e, x⟫) • e

theorem stretch_sub (e : ℝ³) (t : ℝ) (x y : ℝ³) :
    stretch e t x - stretch e t y = stretch e t (x - y) := by
  simp only [stretch, inner_sub_right, mul_sub, sub_smul]; abel

theorem norm_stretch_sq (e : ℝ³) (t : ℝ) (x : ℝ³) :
    ‖stretch e t x‖ ^ 2 = ‖x‖ ^ 2 + (2 * t + t ^ 2 * ‖e‖ ^ 2) * ⟪e, x⟫ ^ 2 := by
  rw [stretch, norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- A stretch along `e` commutes with a rotation about `e`. -/
theorem stretch_rotation {e : ℝ³} {h : M₃} (hh : h ∈ SO3) (he : h.toEuclideanLin e = e) (t : ℝ)
    (x b : ℝ³) :
    h.toEuclideanLin (stretch e t x) + stretch e t b = stretch e t (h.toEuclideanLin x + b) := by
  have h1 : ⟪e, h.toEuclideanLin x⟫ = ⟪e, x⟫ := by
    conv_lhs => rw [← he]
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hh]; simp
  simp only [stretch, map_add, map_smul, he, inner_add_right, h1, mul_add, add_smul]
  abel

theorem eq_zero_of_inner_const {v : ι → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty)
    {a : ℝ³} {c : ℝ} (h : ∀ i, ⟪a, v i⟫ = c) : a = 0 := by
  by_contra ha
  obtain ⟨z, hz⟩ := hv
  have hle : ∀ p ∈ convexHull ℝ (Set.range v), ⟪a, p⟫ = c := by
    intro p hp
    refine convexHull_min (t := {p | ⟪a, p⟫ = c}) ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩; exact h i
    · exact convex_hyperplane (innerₗ ℝ³ a).isLinear _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
  have hpos := norm_pos_iff.mpr ha
  have hmem : z + (δ / 2 / ‖a‖) • a ∈ Metric.ball z δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hpos.ne']
    linarith
  have h1 := hle _ (interior_subset (hball hmem))
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hle z (interior_subset hz)] at h1
  have : 0 < δ / 2 / ‖a‖ * ‖a‖ ^ 2 := by positivity
  linarith

theorem exists_orthogonal {e : ℝ³} (he : e ≠ 0) : ∃ f : ℝ³, f ≠ 0 ∧ ⟪e, f⟫ = 0 := by
  by_contra hcon
  push Not at hcon
  have a1 : (!₂[e 1, -e 0, 0] : ℝ³) = 0 := by
    by_contra h; exact hcon _ h (by rw [inner3]; simp; ring)
  have a2 : (!₂[e 2, 0, -e 0] : ℝ³) = 0 := by
    by_contra h; exact hcon _ h (by rw [inner3]; simp; ring)
  have b1 : e 1 = 0 := by simpa using congrArg (fun x : ℝ³ => x 0) a1
  have b0 : e 0 = 0 := by simpa using congrArg (fun x : ℝ³ => x 1) a1
  have b2 : e 2 = 0 := by simpa using congrArg (fun x : ℝ³ => x 0) a2
  exact he (by ext i; fin_cases i <;> simp [b0, b1, b2])

/-- Two differences of points of a solid make different angles with `e`. -/
theorem exists_two_slopes {v : ι → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty)
    {e : ℝ³} (he : e ≠ 0) :
    ∃ i j k l, ⟪e, v i - v j⟫ ^ 2 * ‖v k - v l‖ ^ 2 ≠ ⟪e, v k - v l⟫ ^ 2 * ‖v i - v j‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, l, hkl⟩ : ∃ k l, v k ≠ v l := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hv
    obtain ⟨_, l, rfl⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
    exact he (eq_zero_of_inner_const ⟨z, hz⟩ (c := ⟪e, v l⟫) fun i => by rw [h i l])
  obtain ⟨P, hP⟩ : ∃ P, P = ‖v k - v l‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⟪e, v k - v l⟫ ^ 2 := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hkl)) 2
  have hq : ∀ i j, P * ⟪e, v i - v j⟫ ^ 2 = K * ⟪v i - v j, v i - v j⟫ := fun i j => by
    rw [real_inner_self_eq_norm_sq, hP, hK]; linarith [hcon i j k l]
  -- the polar form vanishes on the differences from `v l`
  have hpol : ∀ i j, P * ⟪e, v i - v l⟫ * ⟪e, v j - v l⟫ = K * ⟪v i - v l, v j - v l⟫ := by
    intro i j
    have h1 := hq i l
    have h2 := hq j l
    have h3 := hq i j
    simp only [inner_sub_left, inner_sub_right] at h1 h2 h3 ⊢
    rw [real_inner_comm (v i) (v l), real_inner_comm (v j) (v l)] at *
    rw [real_inner_comm (v i) (v j)] at *
    linarith
  have hvec : ∀ j, (P * ⟪e, v j - v l⟫) • e - K • (v j - v l) = 0 := fun j =>
    eq_zero_of_inner_const hv (c := ⟪(P * ⟪e, v j - v l⟫) • e - K • (v j - v l), v l⟫) fun i => by
      rw [← sub_eq_zero, ← inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (v i - v l) (v j - v l)]
      linarith [hpol i j]
  have hall : ∀ f : ℝ³, (P * ⟪e, f⟫) • e - K • f = 0 := fun f =>
    eq_zero_of_inner_const hv (c := ⟪(P * ⟪e, f⟫) • e - K • f, v l⟫) fun j => by
      have h1 := congrArg (fun x => ⟪x, f⟫) (hvec j)
      simp only [inner_zero_left, inner_sub_left (_ • _), real_inner_smul_left] at h1
      rw [← sub_eq_zero, ← inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (v j - v l) f]
      linarith
  obtain ⟨f, hf, hef⟩ := exists_orthogonal he
  have h1 := hall f
  rw [hef, mul_zero, zero_smul, zero_sub, neg_eq_zero] at h1
  have hK0 : K = 0 := (smul_eq_zero.mp h1).resolve_right hf
  have h2 := hall e
  rw [hK0, zero_smul, sub_zero, real_inner_self_eq_norm_sq] at h2
  have : 0 < P * ‖e‖ ^ 2 := mul_pos hPpos (pow_pos (norm_pos_iff.mpr he) 2)
  exact (smul_eq_zero.mp h2).elim this.ne' he

/-- Some arbitrarily small stretch of a solid is not similar to it. -/
theorem exists_stretch_not_similar [Finite ι] {v : ι → ℝ³}
    (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) {e : ℝ³} (he : e ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ¬ ∃ (r : ℝ) (f : ℝ³ →ᵃⁱ[ℝ] ℝ³),
      Set.range (fun i => stretch e t (v i)) = (fun x => r • f x) '' Set.range v := by
  obtain ⟨i, j, k, l, hne⟩ := exists_two_slopes hv he
  let s : ℝ → ℝ := fun t => 2 * t + t ^ 2 * ‖e‖ ^ 2
  have hQ : 0 < ‖v k - v l‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr fun h => hne ?_) 2
    rw [h]; simp
  have hden : ∀ t : ℝ, 0 < t → 0 < ‖v k - v l‖ ^ 2 + s t * ⟪e, v k - v l⟫ ^ 2 := fun t ht => by
    have : 0 ≤ s t * ⟪e, v k - v l⟫ ^ 2 := by simp only [s]; positivity
    linarith
  let g : ℝ → ℝ := fun t => (‖v i - v j‖ ^ 2 + s t * ⟪e, v i - v j⟫ ^ 2) /
    (‖v k - v l‖ ^ 2 + s t * ⟪e, v k - v l⟫ ^ 2)
  have hinj : Set.InjOn g (Set.Ioo 0 δ) := by
    intro a ha b hb hab
    have h1 := (div_eq_div_iff (hden a ha.1).ne' (hden b hb.1).ne').mp hab
    have h2 : (a - b) * (2 + (a + b) * ‖e‖ ^ 2) *
        (⟪e, v i - v j⟫ ^ 2 * ‖v k - v l‖ ^ 2 - ⟪e, v k - v l⟫ ^ 2 * ‖v i - v j‖ ^ 2) = 0 := by
      simp only [s] at h1
      linear_combination h1
    have h3 : 0 < 2 + (a + b) * ‖e‖ ^ 2 := by
      have := mul_nonneg (add_pos ha.1 hb.1).le (sq_nonneg ‖e‖)
      linarith
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right h3.ne')
    · exact absurd (sub_eq_zero.mp h4) hne
  -- a similar family has the same ratios of distances, and there are finitely many of these
  let F : Set ℝ := Set.range fun a : (ι × ι) × (ι × ι) =>
    ‖v a.1.1 - v a.1.2‖ ^ 2 / ‖v a.2.1 - v a.2.2‖ ^ 2
  obtain ⟨_, ⟨t, ht, rfl⟩, htF⟩ :=
    ((Set.Ioo_infinite hδ).image hinj).exists_notMem_finite (Set.finite_range _ : F.Finite)
  refine ⟨t, ht, ?_⟩
  rintro ⟨r, f, hrf⟩
  have hx : ∀ a, ∃ b, r • f (v b) = stretch e t (v a) := by
    intro a
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hrf.subset ⟨a, rfl⟩
    exact ⟨b, hb⟩
  choose σ hσ using hx
  have hd : ∀ a b, ‖v a - v b‖ ^ 2 + s t * ⟪e, v a - v b⟫ ^ 2 = r ^ 2 * ‖v (σ a) - v (σ b)‖ ^ 2 := by
    intro a b
    rw [← norm_stretch_sq, ← stretch_sub, ← hσ, ← hσ, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← dist_eq_norm (f _), f.dist_map, dist_eq_norm]
  have hr : r ^ 2 ≠ 0 := by
    intro h0
    have := hden t ht.1
    rw [hd, h0, zero_mul] at this
    exact lt_irrefl _ this
  refine htF ⟨((σ i, σ j), (σ k, σ l)), ?_⟩
  simp only [g]
  rw [hd, hd, mul_div_mul_left _ _ hr]

end Robust

namespace MinimalityExtra

theorem rigidNopertIsRobustInClass : RigidNopertIsRobustInClass := by
  intro n v H hn h hfit
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ε, hε, K⟩ := Robust.exists_radius (v := v) h hfit
  refine ⟨ε, hε, fun w hw hs hR => ?_⟩
  obtain ⟨Ri, hRi, Ro, hRo, o, hp⟩ := Robust.exists_pass_of_isRupert hR
  exact K w hw hs Ri hRi Ro hRo o hp

/-- The case `H = {1}`: no symmetry is asked of `w`. -/
theorem robust_of_rigid {n : ℕ} {v : Fin n → ℝ³} (h : RigidToFirstOrder v)
    (hfit : ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o, ShadowFits v Ri o Ro →
        Ri = Ro ∨ (∃ c : ℝ³, ∀ i, ∃ j, v j = (2 : ℝ) • c - v i) ∧ Ri = Robust.halfTurn * Ro) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w) := by
  obtain ⟨i⟩ := Robust.nonempty_of_fit (v := v) fun Ri hRi Ro hRo o ho =>
    (hfit Ri hRi Ro hRo o ho).imp_right And.right
  obtain ⟨ε, hε, K⟩ := rigidNopertIsRobustInClass n v {1} i.pos h fun Ri hRi Ro hRo o ho =>
    ⟨1, rfl, by
      rw [Matrix.mul_one, Matrix.mul_one]; exact hfit Ri hRi Ro hRo o ho⟩
  refine ⟨ε, hε, fun w hw => K w hw ?_⟩
  rintro _ rfl
  exact ⟨0, fun x hx => by simpa using hx⟩

theorem rigidNopertIsRobust : RigidNopertIsRobust := fun _ _ h hfit =>
  robust_of_rigid h fun Ri hRi Ro hRo o ho => Or.inl (hfit Ri hRi Ro hRo o ho)

theorem centralRigidNopertIsRobust : CentralRigidNopertIsRobust := fun _ _ c hc h hfit =>
  robust_of_rigid h fun Ri hRi Ro hRo o ho => (hfit Ri hRi Ro hRo o ho).imp_right fun h => ⟨⟨c, hc⟩, h⟩

theorem rigidHasNoMirror : RigidHasNoMirror := by
  intro n v c m hn hm hs h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨ω, hω, hmω⟩ := Robust.exists_orthogonal hm0
  obtain ⟨a, ha, H⟩ := h m ω (-cross ω c) hm0 hω
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪a, v j⟫
  obtain ⟨j, hj⟩ := hs i
  have hij : ⟪a, v j⟫ = ⟪a, v i⟫ := by
    rw [hj, inner_sub_right, inner_smul_right, ha, mul_zero, sub_zero]
  have h1 := H i hi
  have h2 := H j (fun k => hij ▸ hi k)
  -- the point `y = v i + v j - 2 c` lies in the plane of `a` and `ω`
  have hy : ⟪m, v i + v j - (2 : ℝ) • c⟫ = 0 := by
    have e : v i + v j - (2 : ℝ) • c = (2 : ℝ) • (v i - c) - (2 * ⟪m, v i - c⟫) • m := by
      rw [hj]; module
    rw [e, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hm]
    ring
  have hsum : 0 < ⟪a, cross ω (v i + v j - (2 : ℝ) • c)⟫ := by
    have e : cross ω (v i + v j - (2 : ℝ) • c) =
        (cross ω (v i) + -cross ω c) + (cross ω (v j) + -cross ω c) := by
      ext k; fin_cases k <;> simp [cross] <;> ring
    rw [e, inner_add_right]; exact add_pos h1 h2
  generalize v i + v j - (2 : ℝ) • c = y at hy hsum
  have hD : ∀ k, m k * ⟪a, cross ω y⟫ = 0 := by
    rw [Robust.inner3] at ha hmω hy
    intro k
    rw [Robust.inner3]
    fin_cases k <;> simp [cross, -mul_eq_zero]
    · linear_combination (ω 1 * y 2 - ω 2 * y 1) * ha + (y 1 * a 2 - y 2 * a 1) * hmω +
        (a 1 * ω 2 - a 2 * ω 1) * hy
    · linear_combination (ω 2 * y 0 - ω 0 * y 2) * ha + (y 2 * a 0 - y 0 * a 2) * hmω +
        (a 2 * ω 0 - a 0 * ω 2) * hy
    · linear_combination (ω 0 * y 1 - ω 1 * y 0) * ha + (y 0 * a 1 - y 1 * a 0) * hmω +
        (a 0 * ω 1 - a 1 * ω 0) * hy
  exact hm0 (by ext k; exact (mul_eq_zero.mp (hD k)).resolve_right hsum.ne')

theorem rigidNopertWithAxisIsNotIsolated : RigidNopertWithAxisIsNotIsolated := by
  intro n v H e he hv hH h hfit ε hε
  have hn : 0 < n := by
    obtain ⟨z, hz⟩ := hv
    obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
    exact i.pos
  obtain ⟨ε', hε', K⟩ := rigidNopertIsRobustInClass n v H hn h hfit
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + ∑ i, ‖⟪e, v i⟫ • e‖ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨t, ht, hsim⟩ := Robust.exists_stretch_not_similar hv he (div_pos (lt_min hε hε') hC0)
  have hnear : ∀ i, ‖Robust.stretch e t (v i) - v i‖ < min ε ε' := by
    intro i
    have h1 := Finset.single_le_sum (f := fun j => ‖⟪e, v j⟫ • e‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
    have h2 : ‖⟪e, v i⟫ • e‖ ≤ C := by linarith
    rw [Robust.stretch, add_sub_cancel_left, mul_smul, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left h2 ht.1.le).trans_lt ((lt_div_iff₀ hC0).mp ht.2)
  refine ⟨fun i => Robust.stretch e t (v i), fun i => (hnear i).trans_le (min_le_left _ _),
    K _ (fun i => (hnear i).trans_le (min_le_right _ _)) ?_, hsim⟩
  intro g hg
  obtain ⟨hgS, hge, b, hb⟩ := hH g hg
  refine ⟨Robust.stretch e t b, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hb ⟨i, rfl⟩
  refine ⟨j, ?_⟩
  simp only at hj ⊢
  rw [Robust.stretch_rotation hgS hge, hj]

/-- The hypotheses of `RigidNopertIsRobust` exclude every symmetry of a solid.  A symmetry other than a
point reflection would make it a limit of Rupert solids (`SymmetricIsLimitOfRupert`), and with a point
reflection each shadow fits onto itself after a half-turn. -/
theorem eq_id_of_rigid {n : ℕ} {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty)
    (h : RigidToFirstOrder v)
    (hfit : ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o, ShadowFits v Ri o Ro → Ri = Ro)
    (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) (hg : Set.MapsTo g (Set.range v) (Set.range v)) : g = AffineIsometry.id := by
  rcases robustNopertSymmetry n v hv (rigidNopertIsRobust n v h hfit) g hg with h1 | ⟨c, hc⟩
  · exact h1
  exfalso
  have h1 : Robust.halfTurn = 1 := by
    refine hfit _ Robust.halfTurn_mem 1 (one_mem _) ((2 : ℝ) • proj_xy c) fun i => ?_
    obtain ⟨j, hj⟩ := hg ⟨i, rfl⟩
    refine subset_convexHull ℝ _ ⟨j, ?_⟩
    simp only [hj, hc, Robust.proj_halfTurn]
    ext k
    fin_cases k <;> simp [proj_xy, Equiv.pointReflection_apply] <;> ring
  have := congrFun (congrFun h1 0) 0
  norm_num [Robust.halfTurn] at this

end MinimalityExtra
