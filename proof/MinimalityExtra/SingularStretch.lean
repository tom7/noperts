module

public import MinimalityExtra.SingularLimits
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Stretched noperts (see `SingularFlexStatements.lean`) -/

@[expose] public section

open Filter Topology Minimality
open scoped RealInnerProductSpace Matrix

namespace Robust

open MinimalityExtra hiding cross

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {n : ℕ} {ι : Type*}

/-! ## Orthonormal rows -/

/-- Two orthonormal rows and their cross product form a rotation. -/
theorem mem_SO3_of_rows {x y : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) :
    (!![x 0, x 1, x 2; y 0, y 1, y 2; x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] : M₃) ∈ SO3 := by
  have lag : (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 = 1 := by
    linear_combination (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * hx + hy - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * hxy
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hx
    · linear_combination hxy
    · ring
    · linear_combination hxy
    · linear_combination hy
    · ring
    · ring
    · ring
    · linear_combination lag
  · rw [Matrix.det_fin_three]; simp
    linear_combination lag

/-- The first two rows of `M` in an orthonormal basis of their plane. -/
theorem exists_orthonormal_rows (M : M₃) {a b c : ℝ} (ha : (M * Mᵀ) 0 0 = a) (hb : (M * Mᵀ) 0 1 = b) (hc : (M * Mᵀ) 1 1 = c)
    (ha0 : 0 < a) (hd : 0 < c - b ^ 2 / a) :
    ∃ U ∈ SO3, ∀ x, sh M x 0 = √a * sh U x 0 ∧ sh M x 1 = b / √a * sh U x 0 + √(c - b ^ 2 / a) * sh U x 1 := by
  obtain ⟨p, hp⟩ : ∃ p, p = √a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(c - b ^ 2 / a) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.sqrt_pos.2 ha0
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hd
  have hp2 : p ^ 2 = a := by rw [hp]; exact Real.sq_sqrt ha0.le
  have hr2 : r ^ 2 = c - b ^ 2 / p ^ 2 := by rw [hr, hp2]; exact Real.sq_sqrt hd.le
  rw [← hp, ← hr]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at ha hb hc
  let x : Fin 3 → ℝ := fun k => M 0 k / p
  let y : Fin 3 → ℝ := fun k => (M 1 k - b / p * x k) / r
  have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simp only [x]; field_simp; rw [hp2]; linear_combination ha
  have hMx : M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 = b / p := by
    simp only [x]; field_simp; linear_combination hb
  have hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by
    have : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 =
        ((M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2) - b / p * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / r := by
      simp only [y]; ring
    rw [this, hMx, hx]; simp
  have hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ((M 1 0 * M 1 0 + M 1 1 * M 1 1 + M 1 2 * M 1 2)
        - 2 * (b / p) * (M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * x 2) + (b / p) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / r ^ 2 := by
      simp only [y]; ring
    rw [this, hMx, hx, hc, hr2, div_eq_one_iff_eq (by rw [← hr2]; positivity)]
    ring
  refine ⟨_, mem_SO3_of_rows hx hy hxy, fun z => ?_⟩
  simp only [sh_eq]
  simp only [x, y]
  constructor
  · simp; field_simp
  · simp; field_simp; ring

/-- A passage for two matrices with triangular factors gives one for the rotations, if the factor of the inner copy
enlarges the shadow. -/
theorem Pass.of_triangular {v : ι → ℝ³} {M N U V : M₃} {o : ℝ²} {p q r p' q' r' : ℝ} (hp : 0 < p') (hr : 0 < r')
    (hM : ∀ x, sh M x 0 = p * sh U x 0 ∧ sh M x 1 = q * sh U x 0 + r * sh U x 1)
    (hN : ∀ x, sh N x 0 = p' * sh V x 0 ∧ sh N x 1 = q' * sh V x 0 + r' * sh V x 1) (h : Pass v M o N)
    (hgrow : ∀ m : ℝ², m ≠ 0 → ∀ i, ∃ j, m 0 * sh U (v i) 0 + m 1 * sh U (v i) 1 ≤
      (p / p' * m 0 + (q - p * q' / p') / r' * m 1) * sh U (v j) 0 + r / r' * m 1 * sh U (v j) 1) :
    ∃ o', Pass v U o' V := by
  refine ⟨!₂[o 0 / p', (o 1 - q' * (o 0 / p')) / r'], fun m hm i => ?_⟩
  obtain ⟨j, hj⟩ := hgrow m hm i
  have hm' : (!₂[(m 0 - q' * (m 1 / r')) / p', m 1 / r'] : ℝ²) ≠ 0 := by
    intro h0
    have h1 : m 1 / r' = 0 := by simpa using congrArg (fun x : ℝ² => x 1) h0
    have h2 : (m 0 - q' * (m 1 / r')) / p' = 0 := by simpa using congrArg (fun x : ℝ² => x 0) h0
    rw [h1, mul_zero, sub_zero] at h2
    have h3 : m 1 = 0 := (div_eq_zero_iff.1 h1).resolve_right hr.ne'
    have h4 : m 0 = 0 := (div_eq_zero_iff.1 h2).resolve_right hp.ne'
    exact hm (by ext k; fin_cases k <;> simp [h3, h4])
  obtain ⟨k, hk⟩ := h _ hm' j
  refine ⟨k, ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, (hM _).1, (hM _).2, (hN _).1, (hN _).2] at hk ⊢
  simp at hk ⊢
  have e1 : sh V (v k) 0 * m 0 + sh V (v k) 1 * m 1 =
      p' * sh V (v k) 0 * ((m 0 - q' * (m 1 / r')) / p') + (q' * sh V (v k) 0 + r' * sh V (v k) 1) * (m 1 / r') := by
    field_simp; ring
  have e2 : (p / p' * m 0 + (q - p * q' / p') / r' * m 1) * sh U (v j) 0 + r / r' * m 1 * sh U (v j) 1 =
      p * sh U (v j) 0 * ((m 0 - q' * (m 1 / r')) / p') + (q * sh U (v j) 0 + r * sh U (v j) 1) * (m 1 / r') := by
    field_simp; ring
  have e3 : o 0 / p' * m 0 + (o 1 - q' * (o 0 / p')) / r' * m 1 =
      o 0 * ((m 0 - q' * (m 1 / r')) / p') + o 1 * (m 1 / r') := by
    field_simp; ring
  linarith

/-- If the origin is well inside, a factor close to `1 + σ l`, up to errors that are small against `σ`, enlarges the
shadow. -/
theorem grow {v : ι → ℝ³} [Finite ι] [Nonempty ι] {U : M₃} (hU : U ∈ SO3) {c C : ℝ} (hc : ∀ x : ℝ³, ∃ i, c * ‖x‖ ≤ ⟪x, v i⟫)
    (hC : ∀ i, ‖v i‖ ≤ C) {σ l η α β γ : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hη : 3 * η * C ≤ l * c)
    (hα : |α - l| ≤ η) (hβ : |β| ≤ η) (hγ : |γ - l| ≤ η) (m : ℝ²) (i : ι) :
    ∃ j, m 0 * sh U (v i) 0 + m 1 * sh U (v i) 1 ≤
      ((1 + σ * α) * m 0 + σ * β * m 1) * sh U (v j) 0 + (1 + σ * γ) * m 1 * sh U (v j) 1 := by
  have hin : ∀ y : ℝ², m 0 * y 0 + m 1 * y 1 = ⟪m, y⟫ := fun y => by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ⟪m, sh U (v j)⟫
  refine ⟨j, ?_⟩
  have h1 := hj i
  -- the highest point is at least `c ‖m‖` high
  have h2 : c * ‖m‖ ≤ ⟪m, sh U (v j)⟫ := by
    obtain ⟨k, hk⟩ := hc (Uᵀ.toEuclideanLin !₂[m 0, m 1, 0])
    rw [inner_lift] at hk
    have e : ‖Uᵀ.toEuclideanLin (!₂[m 0, m 1, 0] : ℝ³)‖ = ‖m‖ := by
      rw [RupertStab.rot_norm (transpose_mem hU), ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner3, ← hin]
      simp
    rw [e] at hk
    exact hk.trans (hj k)
  have hm0 : |m 0| ≤ ‖m‖ := by simpa using PiLp.norm_apply_le m 0
  have hm1 : |m 1| ≤ ‖m‖ := by simpa using PiLp.norm_apply_le m 1
  have hs : ‖sh U (v j)‖ ≤ C := (norm_sh_le hU _).trans (hC j)
  have hs0 : |sh U (v j) 0| ≤ C := (by simpa using PiLp.norm_apply_le (sh U (v j)) 0 : |sh U (v j) 0| ≤ ‖sh U (v j)‖).trans hs
  have hs1 : |sh U (v j) 1| ≤ C := (by simpa using PiLp.norm_apply_le (sh U (v j)) 1 : |sh U (v j) 1| ≤ ‖sh U (v j)‖).trans hs
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hβ
  have three : ∀ x y z : ℝ, |x| ≤ η → |y| ≤ ‖m‖ → |z| ≤ C → -(η * ‖m‖ * C) ≤ x * y * z := by
    intro x y z hx hy hz
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hη0) hz (abs_nonneg _) (by positivity)
  have t1 := three _ _ _ hα hm0 hs0
  have t2 := three _ _ _ hβ hm1 hs0
  have t3 := three _ _ _ hγ hm1 hs1
  rw [← hin] at h1 h2
  rw [← hin] at h1
  have h3 : 0 ≤ l * (m 0 * sh U (v j) 0 + m 1 * sh U (v j) 1) + ((α - l) * m 0 * sh U (v j) 0 + β * m 1 * sh U (v j) 0 +
      (γ - l) * m 1 * sh U (v j) 1) := by
    have h4 := mul_le_mul_of_nonneg_left h2 hl.le
    have h5 := mul_le_mul_of_nonneg_right hη (norm_nonneg m)
    linarith
  have h6 := mul_nonneg hσ.le h3
  linarith

/-! ## Asymptotics of the triangular factors -/

theorem tendsto_factors {a b c a' b' c' σ : ℕ → ℝ} {l : ℝ} (la : Tendsto a atTop (𝓝 1)) (lb : Tendsto b atTop (𝓝 0))
    (lc : Tendsto c atTop (𝓝 1)) (la' : Tendsto a' atTop (𝓝 1)) (lb' : Tendsto b' atTop (𝓝 0)) (lc' : Tendsto c' atTop (𝓝 1))
    (hσ : ∀ k, 0 < σ k) (da : Tendsto (fun k => (a k - a' k) / σ k) atTop (𝓝 (2 * l)))
    (db : Tendsto (fun k => (b k - b' k) / σ k) atTop (𝓝 0)) (dc : Tendsto (fun k => (c k - c' k) / σ k) atTop (𝓝 (2 * l))) :
    Tendsto (fun k => (√(a k) / √(a' k) - 1) / σ k) atTop (𝓝 l) ∧
    Tendsto (fun k => (b k / √(a k) - √(a k) * (b' k / √(a' k)) / √(a' k)) / √(c' k - b' k ^ 2 / a' k) / σ k) atTop (𝓝 0) ∧
    Tendsto (fun k => (√(c k - b k ^ 2 / a k) / √(c' k - b' k ^ 2 / a' k) - 1) / σ k) atTop (𝓝 l) := by
  have ld : Tendsto (fun k => c k - b k ^ 2 / a k) atTop (𝓝 1) := by
    have := lc.sub ((lb.pow 2).div la one_ne_zero); simpa using this
  have ld' : Tendsto (fun k => c' k - b' k ^ 2 / a' k) atTop (𝓝 1) := by
    have := lc'.sub ((lb'.pow 2).div la' one_ne_zero); simpa using this
  have sq1 : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 1) → Tendsto (fun k => √(f k)) atTop (𝓝 1) := fun {f} hf => by
    have := (Real.continuous_sqrt.tendsto 1).comp hf; rwa [Real.sqrt_one] at this
  have pos : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 1) → ∀ᶠ k in atTop, 0 < f k := fun hf => hf.eventually (lt_mem_nhds one_pos)
  have quot : ∀ {f g : ℕ → ℝ}, Tendsto f atTop (𝓝 1) → Tendsto g atTop (𝓝 1) →
      Tendsto (fun k => (f k - g k) / σ k) atTop (𝓝 (2 * l)) → Tendsto (fun k => (√(f k) / √(g k) - 1) / σ k) atTop (𝓝 l) := by
    intro f g hf hg hfg
    have h1 := hfg.div (((sq1 hf).add (sq1 hg)).mul (sq1 hg)) (by norm_num)
    have e : 2 * l / ((1 + 1) * 1) = l := by ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [pos hf, pos hg] with k h2 h3
    have h4 := Real.sqrt_pos.2 h2
    have h5 := Real.sqrt_pos.2 h3
    have h6 := hσ k
    have e1 : f k - g k = (√(f k) - √(g k)) * (√(f k) + √(g k)) := by
      have a1 := Real.sq_sqrt h2.le
      have a2 := Real.sq_sqrt h3.le
      linear_combination a2 - a1
    simp only [Pi.div_apply]
    rw [e1]
    field_simp
  refine ⟨quot la la' da, ?_, quot ld ld' ?_⟩
  · have h1 := ((db.sub ((lb'.mul da).div la' one_ne_zero)).div (sq1 la) one_ne_zero).div (sq1 ld') one_ne_zero
    have e : (0 - 0 * (2 * l) / 1) / 1 / 1 = (0 : ℝ) := by ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [pos la, pos la', pos ld'] with k h2 h3 h7
    have h4 := Real.sqrt_pos.2 h2
    have h5 := Real.sqrt_pos.2 h3
    have h6 := hσ k
    have h8 := Real.sqrt_pos.2 h7
    have a1 := Real.sq_sqrt h2.le
    have a2 := Real.sq_sqrt h3.le
    simp only [Pi.div_apply]
    generalize √(c' k - b' k ^ 2 / a' k) = r at h8 ⊢
    generalize √(a k) = x at h4 a1 ⊢
    generalize √(a' k) = y at h5 a2 ⊢
    rw [← a1, ← a2]
    field_simp
    ring
  · have h1 := dc.sub (((db.mul (lb.add lb')).div la one_ne_zero).sub (((lb'.pow 2).mul da).div (la.mul la') (by norm_num)))
    have e : 2 * l - (0 * (0 + 0) / 1 - 0 ^ 2 * (2 * l) / (1 * 1)) = 2 * l := by ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [pos la, pos la'] with k h2 h3
    have h6 := hσ k
    simp only [Pi.div_apply]
    field_simp
    ring

/-! ## The passage of the old solid -/

theorem Pass.translate {v : ι → ℝ³} {M N : M₃} {o : ℝ²} (h : Pass v M o N) (z : ℝ³) :
    Pass (fun i => v i - z) M (o + sh M z - sh N z) N := by
  intro m hm i
  obtain ⟨j, hj⟩ := h m hm i
  refine ⟨j, ?_⟩
  simp only [sh_sub_right, inner_add_right, inner_sub_right] at hj ⊢
  linarith

/-- A solid contains a ball around some point. -/
theorem exists_inner_ball {v : ι → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ (z : ℝ³) (c : ℝ), 0 < c ∧ ∀ x : ℝ³, ∃ i, c * ‖x‖ ≤ ⟪x, v i - z⟫ := by
  obtain ⟨z, hz⟩ := hv
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
  refine ⟨z, δ / 2, half_pos hδ, fun x => ?_⟩
  by_cases hx : x = 0
  · obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, interior_subset hz⟩
    exact ⟨i, by simp [hx]⟩
  have hpos := norm_pos_iff.mpr hx
  have hmem : z + (δ / 2 / ‖x‖) • x ∈ Metric.ball z δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    linarith
  by_contra hcon
  push Not at hcon
  have h1 := convexHull_min (t := {y : ℝ³ | ⟪x, y⟫ < ⟪x, z⟫ + δ / 2 * ‖x‖}) (by
    rintro _ ⟨i, rfl⟩
    have := hcon i
    rw [inner_sub_right] at this
    change ⟪x, v i⟫ < _
    linarith) (convex_halfSpace_lt (innerₗ ℝ³ x).isLinear _) (interior_subset (hball hmem))
  have h2 : ⟪x, z + (δ / 2 / ‖x‖) • x⟫ < ⟪x, z⟫ + δ / 2 * ‖x‖ := h1
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 : δ / 2 / ‖x‖ * ‖x‖ ^ 2 = δ / 2 * ‖x‖ := by field_simp
  linarith

theorem tel_stretch (B : M₃) (t : ℝ) (x : ℝ³) : (1 + t • B).toEuclideanLin x = x + t • B.toEuclideanLin x := by
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, tel_apply]; fin_cases i <;> simp <;> ring

/-- The metric of the solid stretched by `1 + t B`, on the screen of the copy `R`. -/
def gram (B R : M₃) (t : ℝ) : M₃ := (R * (1 + t • B)) * (R * (1 + t • B))ᵀ

theorem gram_eq {B R : M₃} (hB : Bᵀ = B) (hR : R * Rᵀ = 1) (t : ℝ) :
    gram B R t = 1 + t • ((2 : ℝ) • (R * B * Rᵀ) + t • (R * (B * B) * Rᵀ)) := by
  have : gram B R t = R * Rᵀ + t • ((2 : ℝ) • (R * B * Rᵀ) + t • (R * (B * B) * Rᵀ)) := by
    rw [gram, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      Matrix.mul_assoc]
    module
  rw [this, hR]

/-- Passages of the stretched solids give a passage of the old solid, if on the screens the metric of the inner copy is
larger by `2 l σ`, up to errors that are small against `σ`. -/
theorem exists_pass_of_growth {v : Fin n → ℝ³} (hv : (interior (convexHull ℝ (Set.range v))).Nonempty) {B : M₃}
    {t σ : ℕ → ℝ} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {A R : M₃} {l : ℝ} (hl : 0 < l) (lt : Tendsto t atTop (𝓝 0))
    (hσ : ∀ k, 0 < σ k) (hA : A ∈ SO3) (hR : R ∈ SO3) (lA : Tendsto Ri atTop (𝓝 A)) (lR : Tendsto Ro atTop (𝓝 R))
    (hp : ∀ k, Pass (fun i => v i + t k • B.toEuclideanLin (v i)) (Ri k) (o k) (Ro k)) {S : M₃}
    (lS : Tendsto (fun k => (σ k)⁻¹ • (gram B (Ri k) (t k) - gram B (Ro k) (t k))) atTop (𝓝 ((2 : ℝ) • S)))
    (h00 : S 0 0 = l) (h01 : S 0 1 = 0) (h11 : S 1 1 = l) :
    ∃ U ∈ SO3, ∃ V ∈ SO3, ∃ o', Pass v U o' V := by
  have := nonempty_of_spans hv
  obtain ⟨z, c, hc, hin⟩ := exists_inner_ball hv
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, ‖v i - z‖ ≤ C := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i - z‖
    exact ⟨_, hi⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary _))
  have lgram : ∀ {T : ℕ → M₃} {T₀ : M₃}, T₀ ∈ SO3 → Tendsto T atTop (𝓝 T₀) → Tendsto (fun k => gram B (T k) (t k)) atTop (𝓝 1) := by
    intro T T₀ hT₀ lT
    have h1 : Tendsto (fun k => T k * (1 + t k • B)) atTop (𝓝 (T₀ * (1 + (0 : ℝ) • B))) :=
      lT.mul (tendsto_const_nhds.add (lt.smul_const B))
    have h2 := h1.mul (((continuous_id.matrix_transpose).tendsto _).comp h1)
    rw [zero_smul, add_zero, mul_one, id, mul_transpose_self_of_mem hT₀] at h2
    exact h2
  have ent : ∀ {F : ℕ → M₃} {F₀ : M₃} (i j : Fin 3), Tendsto F atTop (𝓝 F₀) → Tendsto (fun k => F k i j) atTop (𝓝 (F₀ i j)) :=
    fun i j h => ((continuous_id.matrix_elem i j).tendsto _).comp h
  have g1 := lgram hA lA
  have g2 := lgram hR lR
  have a1 : Tendsto (fun k => gram B (Ri k) (t k) 0 0) atTop (𝓝 1) := by simpa using ent 0 0 g1
  have b1 : Tendsto (fun k => gram B (Ri k) (t k) 0 1) atTop (𝓝 0) := by simpa using ent 0 1 g1
  have c1 : Tendsto (fun k => gram B (Ri k) (t k) 1 1) atTop (𝓝 1) := by simpa using ent 1 1 g1
  have a2 : Tendsto (fun k => gram B (Ro k) (t k) 0 0) atTop (𝓝 1) := by simpa using ent 0 0 g2
  have b2 : Tendsto (fun k => gram B (Ro k) (t k) 0 1) atTop (𝓝 0) := by simpa using ent 0 1 g2
  have c2 : Tendsto (fun k => gram B (Ro k) (t k) 1 1) atTop (𝓝 1) := by simpa using ent 1 1 g2
  have dd : ∀ i j, Tendsto (fun k => (gram B (Ri k) (t k) i j - gram B (Ro k) (t k) i j) / σ k) atTop (𝓝 (2 * S i j)) := by
    intro i j
    have := ent i j lS
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at this
    exact this.congr fun k => by rw [div_eq_inv_mul]
  have da := dd 0 0
  have db := dd 0 1
  have dc := dd 1 1
  rw [h00] at da
  rw [h01, mul_zero] at db
  rw [h11] at dc
  obtain ⟨lα, lβ, lγ⟩ := tendsto_factors a1 b1 c1 a2 b2 c2 hσ da db dc
  obtain ⟨η, hη⟩ : ∃ η, η = l * c / (3 * (C + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηC : 3 * η * C ≤ l * c := by
    have h1 : 3 * η * (C + 1) = l * c := by rw [hη]; field_simp
    linarith only [hη0, h1]
  have near : ∀ {f : ℕ → ℝ} {x : ℝ}, Tendsto f atTop (𝓝 x) → ∀ᶠ k in atTop, |f k - x| ≤ η := fun hf =>
    (Metric.tendsto_nhds.1 hf η hη0).mono fun k hk => by rw [Real.dist_eq] at hk; exact hk.le
  have ev0 : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 1) → ∀ᶠ k in atTop, 0 < f k := fun hf => hf.eventually (lt_mem_nhds one_pos)
  have d1 : Tendsto (fun k => gram B (Ri k) (t k) 1 1 - gram B (Ri k) (t k) 0 1 ^ 2 / gram B (Ri k) (t k) 0 0) atTop (𝓝 1) := by
    have := c1.sub ((b1.pow 2).div a1 one_ne_zero); simpa using this
  have d2 : Tendsto (fun k => gram B (Ro k) (t k) 1 1 - gram B (Ro k) (t k) 0 1 ^ 2 / gram B (Ro k) (t k) 0 0) atTop (𝓝 1) := by
    have := c2.sub ((b2.pow 2).div a2 one_ne_zero); simpa using this
  obtain ⟨k, hα, hβ, hγ, ha1, ha2, hd1, hd2⟩ := ((near lα).and ((near lβ).and ((near lγ).and
    ((ev0 a1).and ((ev0 a2).and ((ev0 d1).and (ev0 d2))))))).exists
  obtain ⟨U, hU, hUx⟩ := exists_orthonormal_rows (Ri k * (1 + t k • B)) rfl rfl rfl ha1 hd1
  obtain ⟨V, hV, hVx⟩ := exists_orthonormal_rows (Ro k * (1 + t k • B)) rfl rfl rfl ha2 hd2
  have hp1 : Pass v (Ri k * (1 + t k • B)) (o k) (Ro k * (1 + t k • B)) := by
    have e : ∀ (T : M₃) x, sh (T * (1 + t k • B)) x = sh T (x + t k • B.toEuclideanLin x) := fun T x => by
      rw [sh, MinimalityExtra.tel_mul, tel_stretch, sh]
    intro m hm i
    simp only [e]
    exact hp k m hm i
  change |(√(gram B (Ri k) (t k) 0 0) / √(gram B (Ro k) (t k) 0 0) - 1) / σ k - l| ≤ η at hα
  have hs := hσ k
  obtain ⟨o', ho'⟩ := (hp1.translate z).of_triangular (Real.sqrt_pos.2 ha2) (Real.sqrt_pos.2 hd2) hUx hVx fun m _ i => by
    obtain ⟨j, hj⟩ := grow (v := fun i => v i - z) hU hin hC hs hl hηC hα (by simpa using hβ) hγ m i
    refine ⟨j, hj.trans (le_of_eq ?_)⟩
    have e1 : ∀ x : ℝ, 1 + σ k * ((x - 1) / σ k) = x := fun x => by field_simp; ring
    have e2 : ∀ x : ℝ, σ k * (x / σ k) = x := fun x => by field_simp
    rw [e1, e1, e2]
    rfl
  have h := ho'.translate (-z)
  simp only [sub_neg_eq_add, sub_add_cancel] at h
  exact ⟨U, hU, V, hV, _, h⟩

/-! ## The two kinds of limits -/

theorem entries_of_form {S : M₃} (hS : Sᵀ = S) {l : ℝ} (h : ∀ m : ℝ³, m 2 = 0 → ⟪S.toEuclideanLin m, m⟫ = l * ‖m‖ ^ 2) :
    S 0 0 = l ∧ S 0 1 = 0 ∧ S 1 1 = l := by
  have h1 := h !₂[1, 0, 0] (by simp)
  have h2 := h !₂[0, 1, 0] (by simp)
  have h3 := h !₂[1, 1, 0] (by simp)
  have h4 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  rw [← real_inner_self_eq_norm_sq, inner3, inner3] at h1 h2 h3
  simp only [tel_apply] at h1 h2 h3
  simp at h1 h2 h3
  exact ⟨h1, by linarith, h2⟩

theorem inner_conj (A B : M₃) (m : ℝ³) : ⟪(A * B * Aᵀ).toEuclideanLin m, m⟫ = ⟪Aᵀ.toEuclideanLin m, B.toEuclideanLin (Aᵀ.toEuclideanLin m)⟫ := by
  rw [MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← inner_transpose, real_inner_comm]

theorem inner_tel_symm {B : M₃} (hB : Bᵀ = B) (x y : ℝ³) : ⟪B.toEuclideanLin x, y⟫ = ⟪x, B.toEuclideanLin y⟫ := by
  rw [← inner_transpose, hB]

theorem stretched_near {v : Fin n → ℝ³} {B : M₃} (hv : SpansNopert v) (hB : Bᵀ = B)
    (hF : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ShadowFits v Ri o Ro → Ri ≠ Ro → ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ³, m 2 = 0 →
        ⟪Riᵀ.toEuclideanLin m, B.toEuclideanLin (Riᵀ.toEuclideanLin m)⟫ =
          ⟪Roᵀ.toEuclideanLin m, B.toEuclideanLin (Roᵀ.toEuclideanLin m)⟫ + c * ‖m‖ ^ 2)
    (hW : ∀ u ω τ, IsFreeMotion v u ω τ → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ³, ⟪x, u⟫ = 0 →
      ⟪MinimalityExtra.cross ω x, B.toEuclideanLin x⟫ = -(c * ‖x‖ ^ 2))
    {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) (lt : Tendsto t atTop (𝓝 0)) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3)
    (hRo : ∀ k, Ro k ∈ SO3) (hp : ∀ k, Pass (fun i => v i + t k • B.toEuclideanLin (v i)) (Ri k) (o k) (Ro k)) : False := by
  have := nonempty_of_spans hv.interior_nonempty
  have lw : ∀ i, Tendsto (fun k => v i + t k • B.toEuclideanLin (v i)) atTop (𝓝 (v i)) := fun i => by
    have := (tendsto_const_nhds (x := v i)).add (lt.smul_const (B.toEuclideanLin (v i)))
    simpa using this
  obtain ⟨φ, hφ, A, hA, R, hR, o₀, lA, lR, lo, hfit⟩ := exists_limit_pose lw hRi hRo hp
  have lt1 := lt.comp hφ.tendsto_atTop
  have trT : ∀ {T : ℕ → M₃} {T₀ : M₃}, Tendsto T atTop (𝓝 T₀) → Tendsto (fun k => (T k)ᵀ) atTop (𝓝 T₀ᵀ) := fun h =>
    ((continuous_id.matrix_transpose).tendsto _).comp h
  have cs : ∀ M : M₃, Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := fun M => tendsto_const_nhds
  by_cases hAR : A = R
  · subst hAR
    obtain ⟨ψ, hψ, s, E, E₀, ω, τ, hs, lE, hE, hE₀, hfree⟩ :=
      exists_free_motion hA (fun i => (lw i).comp hφ.tendsto_atTop) (fun k => hRi (φ k)) (fun k => hRo (φ k)) lA lR fun k => hp (φ k)
    obtain ⟨c, hc, hform⟩ := hW _ ω τ hfree
    have t1 := hψ.tendsto_atTop
    have lA' := lA.comp t1
    have lR' := lR.comp t1
    have lt2 := lt1.comp t1
    have hS : (E₀ * B * Aᵀ + A * B * E₀ᵀ)ᵀ = E₀ * B * Aᵀ + A * B * E₀ᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
      abel
    obtain ⟨h00, h01, h11⟩ := entries_of_form (l := 2 * c) hS fun m hm => by
      obtain ⟨x, hx⟩ : ∃ x, x = Aᵀ.toEuclideanLin m := ⟨_, rfl⟩
      have hxm : A.toEuclideanLin x = m := by
        rw [hx, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hA]; simp
      have hxu : ⟪x, viewOf A⟫ = 0 := by
        rw [viewOf, inner_transpose, hxm, inner3]; simp [hm]
      have hn : ‖x‖ = ‖m‖ := by rw [hx, RupertStab.rot_norm (transpose_mem hA)]
      have e0 : ⟪E₀.toEuclideanLin (B.toEuclideanLin x), m⟫ = c * ‖m‖ ^ 2 := by
        rw [hE₀, ← inner_transpose, ← hx, ← hn]
        have := hform x hxu
        have a : ⟪MinimalityExtra.cross ω (B.toEuclideanLin x), x⟫ = -⟪MinimalityExtra.cross ω x, B.toEuclideanLin x⟫ := by
          simp only [inner3]; simp [MinimalityExtra.cross]; ring
        rw [a, this, neg_neg]
      have e1 : ⟪(E₀ * B * Aᵀ).toEuclideanLin m, m⟫ = c * ‖m‖ ^ 2 := by
        rw [MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← hx, e0]
      have e2 : ⟪(A * B * E₀ᵀ).toEuclideanLin m, m⟫ = c * ‖m‖ ^ 2 := by
        rw [MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← inner_transpose, ← hx, inner_tel_symm hB, real_inner_comm,
          inner_transpose, e0]
      rw [map_add, LinearMap.add_apply, inner_add_left, e1, e2]; ring
    obtain ⟨U, hU, V, hV, o', h⟩ := exists_pass_of_growth hv.interior_nonempty (l := 2 * c) (by linarith) lt2
      (σ := fun k => t (φ (ψ k)) * s k) (fun k => mul_pos (ht _) (hs k)) hA hA lA' lR' (fun k => hp (φ (ψ k)))
      (S := E₀ * B * Aᵀ + A * B * E₀ᵀ) (by
        have l1 := ((lE.mul (cs B)).mul (trT lA')).add ((lR'.mul (cs B)).mul (trT lE))
        have l2 := ((lE.mul (cs (B * B))).mul (trT lA')).add ((lR'.mul (cs (B * B))).mul (trT lE))
        have l3 := (l1.const_smul (2 : ℝ)).add (lt2.smul l2)
        rw [zero_smul, add_zero] at l3
        refine l3.congr fun k => ?_
        simp only [Function.comp_apply]
        have hk := hE k
        have h1 : t (φ (ψ k)) ≠ 0 := (ht _).ne'
        have h2 : s k ≠ 0 := (hs k).ne'
        have key : ∀ D : M₃, Ri (φ (ψ k)) * D * (Ri (φ (ψ k)))ᵀ - Ro (φ (ψ k)) * D * (Ro (φ (ψ k)))ᵀ =
            s k • (E k * D * (Ri (φ (ψ k)))ᵀ + Ro (φ (ψ k)) * D * (E k)ᵀ) := by
          intro D
          have h3 : Ri (φ (ψ k)) * D * (Ri (φ (ψ k)))ᵀ = Ro (φ (ψ k)) * D * (Ro (φ (ψ k)) + s k • E k)ᵀ + s k • (E k * D * (Ri (φ (ψ k)))ᵀ) := by
            conv_lhs => rw [hk]
            rw [← hk]
            conv_lhs => rw [show Ri (φ (ψ k)) * D * (Ri (φ (ψ k)))ᵀ = (Ro (φ (ψ k)) + s k • E k) * D * (Ri (φ (ψ k)))ᵀ from by rw [← hk]]
            simp only [Matrix.add_mul, Matrix.smul_mul]
          rw [h3]
          simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul]
          module
        rw [gram_eq hB (mul_transpose_self_of_mem (hRi _)), gram_eq hB (mul_transpose_self_of_mem (hRo _))]
        have h4 : (1 : M₃) + t (φ (ψ k)) • ((2 : ℝ) • (Ri (φ (ψ k)) * B * (Ri (φ (ψ k)))ᵀ) + t (φ (ψ k)) • (Ri (φ (ψ k)) * (B * B) * (Ri (φ (ψ k)))ᵀ)) -
            (1 + t (φ (ψ k)) • ((2 : ℝ) • (Ro (φ (ψ k)) * B * (Ro (φ (ψ k)))ᵀ) + t (φ (ψ k)) • (Ro (φ (ψ k)) * (B * B) * (Ro (φ (ψ k)))ᵀ))) =
            t (φ (ψ k)) • ((2 : ℝ) • (Ri (φ (ψ k)) * B * (Ri (φ (ψ k)))ᵀ - Ro (φ (ψ k)) * B * (Ro (φ (ψ k)))ᵀ) +
              t (φ (ψ k)) • (Ri (φ (ψ k)) * (B * B) * (Ri (φ (ψ k)))ᵀ - Ro (φ (ψ k)) * (B * B) * (Ro (φ (ψ k)))ᵀ)) := by
          module
        rw [h4, key, key]
        have h5 : ∀ X Y : M₃, (2 : ℝ) • s k • X + t (φ (ψ k)) • s k • Y = s k • ((2 : ℝ) • X + t (φ (ψ k)) • Y) := fun X Y => by module
        have h6 : (t (φ (ψ k)) * s k)⁻¹ * t (φ (ψ k)) * s k = 1 := by field_simp
        rw [h5, smul_smul, smul_smul, h6, one_smul])
      h00 h01 h11
    exact not_pass_of_nopert hv hU hV h
  · obtain ⟨c, hc, hform⟩ := hF A hA R hR o₀ hfit hAR
    have hS : (A * B * Aᵀ - R * B * Rᵀ)ᵀ = A * B * Aᵀ - R * B * Rᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
    obtain ⟨h00, h01, h11⟩ := entries_of_form (l := c) hS fun m hm => by
      rw [map_sub, LinearMap.sub_apply, inner_sub_left, inner_conj, inner_conj, hform m hm]; ring
    obtain ⟨U, hU, V, hV, o', h⟩ := exists_pass_of_growth hv.interior_nonempty hc lt1 (σ := fun k => t (φ k)) (fun k => ht _) hA hR lA lR
      (fun k => hp (φ k)) (S := A * B * Aᵀ - R * B * Rᵀ) (by
        have l1 := ((lA.mul (cs B)).mul (trT lA)).sub ((lR.mul (cs B)).mul (trT lR))
        have l2 := ((lA.mul (cs (B * B))).mul (trT lA)).sub ((lR.mul (cs (B * B))).mul (trT lR))
        have l3 := (l1.const_smul (2 : ℝ)).add (lt1.smul l2)
        rw [zero_smul, add_zero] at l3
        refine l3.congr fun k => ?_
        simp only [Function.comp_apply]
        rw [gram_eq hB (mul_transpose_self_of_mem (hRi _)), gram_eq hB (mul_transpose_self_of_mem (hRo _)), add_sub_add_left_eq_sub,
          ← smul_sub, smul_smul, inv_mul_cancel₀ (ht _).ne', one_smul]
        module)
      h00 h01 h11
    exact not_pass_of_nopert hv hU hV h

/-! ## The stretched solid is not similar to the old one -/

theorem stretched_not_similar {v : Fin n → ℝ³} {B : M₃} (hv : SpansNopert v) (hB : Bᵀ = B) (hBs : ∀ c : ℝ, B ≠ c • (1 : M₃)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, ¬ Similar (fun i => v i + t • B.toEuclideanLin (v i)) v := by
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖B.toEuclideanLin x‖ ≤ K * ‖x‖ :=
    ⟨‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖, norm_nonneg _,
      fun x => (LinearMap.toContinuousLinearMap B.toEuclideanLin).le_opNorm x⟩
  refine ⟨1 / (K + 1), by positivity, fun t ht hsim => ?_⟩
  obtain ⟨a, r, L, hr, hL⟩ := SingularNoperts.exists_extension hv hsim
  -- the stretching is `r` times an isometry
  let F : ℝ³ →ₗ[ℝ] ℝ³ := (1 + t • B).toEuclideanLin - r • L.toLinearEquiv.toLinearMap
  have hF : ∀ x, F x = x + t • B.toEuclideanLin x - r • L x := fun x => by
    change (1 + t • B).toEuclideanLin x - r • L x = _
    rw [tel_stretch]
  have hF0 : ∀ f, LinearMap.adjoint F f = 0 := fun f => eq_zero_of_inner_const hv.interior_nonempty (c := ⟪f, a⟫) fun i => by
    rw [LinearMap.adjoint_inner_left, hF, hL i, add_sub_cancel_right]
  have hFx : ∀ x, x + t • B.toEuclideanLin x = r • L x := fun x => by
    rw [← sub_eq_zero, ← hF, ← real_inner_self_nonpos, ← LinearMap.adjoint_inner_left, hF0, inner_zero_left]
  -- so its square is `r ^ 2`
  have hsq : ∀ x y, ⟪x + t • B.toEuclideanLin x, y + t • B.toEuclideanLin y⟫ = r ^ 2 * ⟪x, y⟫ := fun x y => by
    rw [hFx, hFx, real_inner_smul_left, real_inner_smul_right, L.inner_map_map]; ring
  have hdiag : ∀ x, t • B.toEuclideanLin x = (r - 1) • x := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, y = x + t • B.toEuclideanLin x - r • x := ⟨_, rfl⟩
    have h1 : y + t • B.toEuclideanLin y + r • y = 0 := by
      refine ext_inner_right ℝ fun z => ?_
      have e1 := hsq x z
      have e2 : ∀ p q : ℝ³, ⟪p + t • B.toEuclideanLin p, q⟫ = ⟪p, q + t • B.toEuclideanLin q⟫ := fun p q => by
        rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_tel_symm hB]
      have e3 := e2 x z
      rw [inner_zero_left, inner_add_left, e2, hy]
      simp only [inner_sub_left, real_inner_smul_left, e1, e3]
      ring
    have h2 : (1 + r) • y = -(t • B.toEuclideanLin y) := by
      rw [eq_neg_iff_add_eq_zero, ← h1]; module
    have h3 : (1 + r) * ‖y‖ ≤ t * (K * ‖y‖) := by
      have := congrArg norm h2
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht.1.le] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (hK y) ht.1.le
    have h4 : t * K ≤ 1 := by
      have h5 : t * (K + 1) < 1 := by rw [← lt_div_iff₀ (by positivity)]; exact ht.2
      linarith only [h5, ht.1]
    have h6 : y = 0 := by
      rw [← norm_eq_zero]
      nlinarith only [hr, h3, h4, norm_nonneg y]
    rw [h6] at hy
    have h7 := sub_eq_zero.1 hy.symm
    rw [sub_smul, one_smul, ← h7]; abel
  refine hBs ((r - 1) / t) (Matrix.toEuclideanLin.injective ?_)
  ext1 x
  have h8 : B.toEuclideanLin x = t⁻¹ • (t • B.toEuclideanLin x) := by rw [inv_smul_smul₀ ht.1.ne']
  rw [h8, hdiag, smul_smul, map_smul, LinearMap.smul_apply]
  have : (1 : M₃).toEuclideanLin x = x := by simp
  rw [this, div_eq_inv_mul]

theorem dist_stretch_le (v : Fin n → ℝ³) (B : M₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∀ i, dist (v i + t • B.toEuclideanLin (v i)) (v i) < ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + ∑ i, ‖B.toEuclideanLin (v i)‖ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨ε / C, by positivity, fun t ht i => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => ‖B.toEuclideanLin (v j)‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖B.toEuclideanLin (v i)‖ ≤ C) ht.1.le).trans_lt ((lt_div_iff₀ hC0).mp ht.2)

theorem _root_.MinimalityExtra.stretchedNopertIsNopert : StretchedNopertIsNopert := by
  intro n v B hv hB hBs hF hW
  obtain ⟨ε₁, hε₁, H₁⟩ := eventually_similar hv
  obtain ⟨δ₁, hδ₁, D₁⟩ := dist_stretch_le v B hε₁
  obtain ⟨ε₂, hε₂, H₂⟩ := stretched_not_similar hv hB hBs
  suffices h : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, SpansNopert (fun i => v i + t • B.toEuclideanLin (v i)) by
    obtain ⟨ε₃, hε₃, H₃⟩ := h
    refine ⟨min ε₃ (min δ₁ ε₂), lt_min hε₃ (lt_min hδ₁ hε₂), fun t ht => ?_⟩
    have h1 := H₃ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    exact ⟨h1, fun σ hσ => H₂ t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      (H₁ _ (D₁ t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) h1 σ hσ)⟩
  obtain ⟨r, hr, hint⟩ := VertexSplitting.exists_interior_nonempty hv.interior_nonempty
  obtain ⟨δ₂, hδ₂, D₂⟩ := dist_stretch_le v B hr
  by_contra hcon
  have key : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧ ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o,
      Pass (fun i => v i + t • B.toEuclideanLin (v i)) Ri o Ro := by
    intro k
    by_contra hk
    refine hcon ⟨min δ₂ (1 / ((k : ℝ) + 1)), lt_min hδ₂ (by positivity), fun t ht => ⟨not_coplanar_of_interior_range (hint _ fun i => ?_), fun hR => ?_⟩⟩
    · rw [← dist_eq_norm]; exact D₂ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ i
    · exact hk ⟨t, ht.1, ht.2.trans_le (min_le_right _ _), exists_pass_of_isRupert hR⟩
  choose t ht0 ht1 Ri hRi Ro hRo o hp using key
  exact stretched_near hv hB hF hW ht0
    (squeeze_zero (fun k => (ht0 k).le) (fun k => (ht1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat) hRi hRo hp

/-- A solid with such a `B` is not isolated. -/
theorem not_isolated_of_stretch {v : Fin n → ℝ³} {B : M₃}
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, SpansNopert (fun i => v i + t • B.toEuclideanLin (v i)) ∧
      ∀ σ : Equiv.Perm (Fin n), ¬ Similar (fun i => v i + t • B.toEuclideanLin (v i)) (v ∘ σ)) : ¬ IsIsolatedNopert v := by
  rintro ⟨-, ε, hε, hi⟩
  obtain ⟨ε₁, hε₁, H⟩ := h
  obtain ⟨δ, hδ, D⟩ := dist_stretch_le v B hε
  have hpos : 0 < min ε₁ δ := lt_min hε₁ hδ
  have h1 : min ε₁ δ / 2 < min ε₁ δ := by linarith
  obtain ⟨h2, h3⟩ := H (min ε₁ δ / 2) ⟨by linarith, h1.trans_le (min_le_left _ _)⟩
  obtain ⟨σ, hσ⟩ := hi _ h2 (D _ ⟨by linarith, h1.trans_le (min_le_right _ _)⟩)
  exact h3 σ hσ

/-! ## One exceptional rotation -/

/-- At a pure tilt no `B` satisfies the condition of `StretchedNopertIsNopert`. -/
theorem no_stretch_of_tilt {u ω : ℝ³} (hω : ω ≠ 0) (h : ⟪ω, u⟫ = 0) (B : M₃) : ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ³, ⟪x, u⟫ = 0 →
    ⟪MinimalityExtra.cross ω x, B.toEuclideanLin x⟫ = -(c * ‖x‖ ^ 2) := by
  rintro ⟨c, hc, H⟩
  have h1 := H ω h
  have h2 : MinimalityExtra.cross ω ω = 0 := by ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  rw [h2, inner_zero_left] at h1
  have := mul_pos hc (pow_pos (norm_pos_iff.2 hω) 2)
  linarith

/-- At a pure turn of the screen no symmetric `B` satisfies the condition of `StretchedNopertIsNopert`. -/
theorem no_stretch_of_turn {u : ℝ³} (hu : u ≠ 0) (s : ℝ) {B : M₃} (hB : Bᵀ = B) : ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ³, ⟪x, u⟫ = 0 →
    ⟪MinimalityExtra.cross (s • u) x, B.toEuclideanLin x⟫ = -(c * ‖x‖ ^ 2) := by
  rintro ⟨c, hc, H⟩
  obtain ⟨x, hx, hux⟩ := exists_orthogonal hu
  have hxu : ⟪x, u⟫ = 0 := by rw [real_inner_comm]; exact hux
  obtain ⟨y, hy⟩ : ∃ y, y = MinimalityExtra.cross u x := ⟨_, rfl⟩
  have h1 := H x hxu
  have h2 := H y (by rw [hy]; simp only [inner3]; simp [MinimalityExtra.cross]; ring)
  have e1 : MinimalityExtra.cross (s • u) x = s • y := by
    rw [hy]; ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
  have e2 : MinimalityExtra.cross (s • u) y = -(s * ⟪u, u⟫) • x := by
    have : MinimalityExtra.cross (s • u) y = (s * ⟪x, u⟫) • u - (s * ⟪u, u⟫) • x := by
      rw [hy]; ext i; simp only [inner3]; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
    rw [this, hxu]; module
  rw [e1, real_inner_smul_left] at h1
  rw [e2, real_inner_smul_left, ← inner_tel_symm hB, real_inner_comm] at h2
  have h6 : ⟪B.toEuclideanLin x, y⟫ = ⟪y, B.toEuclideanLin x⟫ := real_inner_comm _ _
  rw [h6] at h2
  have h3 : 0 < ⟪u, u⟫ * (c * ‖x‖ ^ 2) :=
    mul_pos (real_inner_self_pos.2 hu) (mul_pos hc (pow_pos (norm_pos_iff.2 hx) 2))
  have h4 : 0 ≤ c * ‖y‖ ^ 2 := by positivity
  have h5 : ⟪u, u⟫ * (s * ⟪y, B.toEuclideanLin x⟫) = ⟪u, u⟫ * -(c * ‖x‖ ^ 2) := by rw [h1]
  linarith

theorem _root_.MinimalityExtra.oneExceptionalRotationIsNotIsolated : OneExceptionalRotationIsNotIsolated := by
  intro n v e ω hv hfit he hs hg honly
  have hn := spansNopert_of_fits hv hfit
  refine ⟨hn, ?_⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = ⟪ω, e⟫ := ⟨_, rfl⟩
  rw [← hsd] at hs
  obtain ⟨g, hgd⟩ : ∃ g, g = MinimalityExtra.cross e ω := ⟨_, rfl⟩
  rw [← hgd] at hg
  obtain ⟨k, hk⟩ : ∃ k, k = ω + s • e := ⟨_, rfl⟩
  let B : M₃ := Matrix.of fun i j => -s * (k i * g j + g i * k j)
  have hBij : ∀ i j, B i j = -s * (k i * g j + g i * k j) := fun _ _ => rfl
  have hBx : ∀ x y : ℝ³, ⟪y, B.toEuclideanLin x⟫ = -s * (⟪y, k⟫ * ⟪g, x⟫ + ⟪y, g⟫ * ⟪k, x⟫) := fun x y => by
    simp only [inner3, tel_apply, hBij]; ring
  have hgpos : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg) 2
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have form : ∀ x : ℝ³, ⟪x, e⟫ = 0 → ⟪MinimalityExtra.cross ω x, B.toEuclideanLin x⟫ = -(s ^ 2 * ‖g‖ ^ 2 * ‖x‖ ^ 2) := by
    intro x hx
    have a1 : ⟪MinimalityExtra.cross ω x, k⟫ = s * ⟪g, x⟫ := by
      rw [hk, hgd, inner_add_right, inner_smul_right]
      simp only [inner3]; simp [MinimalityExtra.cross]; ring
    have a2 : ⟪MinimalityExtra.cross ω x, g⟫ = s * ⟪x, ω⟫ - ⟪ω, ω⟫ * ⟪x, e⟫ := by
      rw [hgd, hsd]; simp only [inner3]; simp [MinimalityExtra.cross]; ring
    have a3 : ⟪k, x⟫ = ⟪x, ω⟫ := by
      rw [hk, inner_add_left, real_inner_smul_left, real_inner_comm x e, hx, mul_zero, add_zero, real_inner_comm]
    have a4 : ⟪g, x⟫ ^ 2 + ⟪x, ω⟫ ^ 2 = ‖g‖ ^ 2 * ‖x‖ ^ 2 := by
      have b1 : ⟪g, x⟫ ^ 2 = ⟪x, x⟫ * (⟪e, e⟫ * ⟪ω, ω⟫ - ⟪ω, e⟫ ^ 2) - ⟪x, e⟫ * (⟪x, e⟫ * ⟪ω, ω⟫ - ⟪ω, e⟫ * ⟪x, ω⟫) +
          ⟪x, ω⟫ * (⟪x, e⟫ * ⟪ω, e⟫ - ⟪e, e⟫ * ⟪x, ω⟫) := by
        rw [hgd]; simp only [inner3]; simp [MinimalityExtra.cross]; ring
      have b2 : ‖g‖ ^ 2 = ⟪e, e⟫ * ⟪ω, ω⟫ - ⟪ω, e⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hgd]; simp only [inner3]; simp [MinimalityExtra.cross]; ring
      rw [b1, b2, hx, hee, real_inner_self_eq_norm_sq x]; ring
    rw [hBx, a1, a2, a3, hx]
    linear_combination -s ^ 2 * a4
  have hBsymm : Bᵀ = B := by ext i j; rw [Matrix.transpose_apply, hBij, hBij]; ring
  refine not_isolated_of_stretch (stretchedNopertIsNopert n v B hn hBsymm (fun c hc => ?_) (fun Ri hRi Ro hRo o ho hne => absurd (hfit Ri hRi Ro hRo o ho) hne)
    fun u ω' τ hf => ?_)
  · have he0 : e ≠ 0 := by rintro rfl; simp at he
    obtain ⟨x, hx0, hx⟩ := exists_orthogonal he0
    have h1 := form x (by rw [real_inner_comm]; exact hx)
    have h2 : B.toEuclideanLin x = c • x := by rw [hc, map_smul, LinearMap.smul_apply]; simp
    rw [h2, inner_smul_right] at h1
    have h3 : ⟪MinimalityExtra.cross ω x, x⟫ = 0 := by simp only [inner3]; simp [MinimalityExtra.cross]; ring
    rw [h3, mul_zero] at h1
    have : 0 < s ^ 2 * ‖g‖ ^ 2 * ‖x‖ ^ 2 := by
      have := norm_pos_iff.2 hx0
      positivity
    linarith
  · obtain ⟨a, c, hc, hu, hω⟩ := honly u ω' τ hf
    have ha : a ≠ 0 := by
      rintro rfl
      exact hf.1 (by rw [hu, zero_smul])
    refine ⟨c * (s ^ 2 * ‖g‖ ^ 2), by positivity, fun x hx => ?_⟩
    rw [hu, inner_smul_right] at hx
    have h1 := form x ((mul_eq_zero.1 hx).resolve_left ha)
    have h2 : MinimalityExtra.cross ω' x = c • MinimalityExtra.cross ω x := by
      rw [hω]; ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
    rw [h2, real_inner_smul_left, h1]; ring

end Robust
