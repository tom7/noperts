module

public import Compact.Shadow
public import Compact.Symmetry

@[expose] public section

/-!
# A quaternion for a rotation

The quaternion of a rotation is a row of `4 q qᵀ`, whose entries are linear in the rotation (`quatK`). If it is scaled so that its largest coordinate is 1, it is in one of
the four charts (`inChart_four`).
-/

namespace Compact

open scoped Matrix

theorem turnMat_mulVec (q₀ : ℝ) (u x : Fin 3 → ℝ) : turnMat q₀ u *ᵥ x = turn q₀ u x := by
  funext i
  fin_cases i <;> simp [turnMat, turn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

/-- The relation of the heights doesn't depend on the scale. -/
def Homogeneous (r : ℝ → ℝ → Prop) : Prop := ∀ ⦃k a b : ℝ⦄, 0 < k → r a b → r (k * a) (k * b)

theorem homogeneous_lt : Homogeneous (· < ·) := fun _ _ _ hk h => mul_lt_mul_of_pos_left h hk
theorem homogeneous_le : Homogeneous (· ≤ ·) := fun _ _ _ hk h => mul_le_mul_of_nonneg_left h hk.le

theorem InsideM.inside {J : Type*} {r : ℝ → ℝ → Prop} (hr : Homogeneous r) {V : J → Fin 3 → ℝ} {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R)
    {q₀ : ℝ} {u : Fin 3 → ℝ} (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) : Inside r V n q₀ u := by
  obtain ⟨τ, h⟩ := h
  refine ⟨qsq q₀ u • τ, fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := h d hd hd0 i
  refine ⟨j, ?_⟩
  rw [← turnMat_mulVec, ← hR, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  exact hr hq hj

/-- The matrix `4 q qᵀ` for the unit quaternion `q` of the rotation `R`; its entries are linear in `R`. -/
def quatK (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + R 0 0 + R 1 1 + R 2 2, R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1;
     R 2 1 - R 1 2, 1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0;
     R 0 2 - R 2 0, R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1;
     R 1 0 - R 0 1, R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2]

/-- `quatK R` has rank one. -/
theorem quatK_mul {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c i j : Fin 4) :
    quatK R c c * quatK R i j = quatK R c i * quatK R c j := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have h3 : R.adjugate = Rᵀ := by
    calc R.adjugate = Rᵀ * R * R.adjugate := by rw [h2, Matrix.one_mul]
      _ = Rᵀ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, hR.2, one_smul, Matrix.mul_one]
  rw [Matrix.adjugate_fin_three] at h3
  simp only [← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2 h3
  simp at h1 h2 h3
  obtain ⟨⟨a1, a2, a3⟩, ⟨-, a4, a5⟩, -, -, a6⟩ := h1
  obtain ⟨⟨b1, b2, b3⟩, ⟨-, b4, b5⟩, -, -, b6⟩ := h2
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩, c7, c8, c9⟩ := h3
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [quatK] <;> linarith

/-- Each rotation has a quaternion. -/
theorem exists_quaternion (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (q₀ : ℝ) (u : Fin 3 → ℝ), 0 < qsq q₀ u ∧ qsq q₀ u • R = turnMat q₀ u := by
  have hK := quatK_mul hR
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => quatK R c c
  have hsum : quatK R 0 0 + quatK R 1 1 + quatK R 2 2 + quatK R 3 3 = 4 := by simp [quatK]; ring
  have hpos : 0 < quatK R c c := by linarith [hc 0, hc 1, hc 2, hc 3]
  -- the row `c`, scaled
  set k := quatK R c c with hk
  obtain ⟨q, hq⟩ : ∃ q : Fin 4 → ℝ, ∀ i, q i = quatK R c i / k := ⟨_, fun _ => rfl⟩
  have hqq : ∀ i j, q i * q j = quatK R i j / k := fun i j => by
    rw [hq, hq, div_mul_div_comm, ← hK, mul_div_mul_left _ _ hpos.ne']
  have e : qsq (q 0) ![q 1, q 2, q 3] = 4 / k := by
    simp only [qsq, dotProduct, Fin.sum_univ_three, sq]
    simp [hqq, ← add_div, ← add_assoc, hsum]
  refine ⟨q 0, ![q 1, q 2, q 3], e ▸ by positivity, ?_⟩
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnMat, sq, hqq] <;> simp [quatK] <;> ring

theorem qsq_smul (k q₀ : ℝ) (u : Fin 3 → ℝ) : qsq (k * q₀) (k • u) = k ^ 2 * qsq q₀ u := by
  unfold qsq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

theorem turnMat_smul (k q₀ : ℝ) (u : Fin 3 → ℝ) : turnMat (k * q₀) (k • u) = k ^ 2 • turnMat q₀ u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring

/-- The quaternion `(q₀, u)` can be scaled so that it is in one of the first `C` charts. -/
def InChart (C : ℕ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∃ k ≠ 0, ∃ c < C, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ k * q₀ = tq c 1 x y z ∧ k • u = uv c 1 x y z

theorem InChart.pose {C : ℕ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : InChart C q₀ u) {R : Matrix (Fin 3) (Fin 3) ℝ} (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) :
    ∃ c < C, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ (∃ k : ℝ, k * q₀ = tq c 1 x y z ∧ k • u = uv c 1 x y z) ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • R = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  obtain ⟨k, hk, c, hc, x, y, z, hx, hy, hz, e1, e2⟩ := h
  refine ⟨c, hc, x, y, z, hx, hy, hz, ⟨k, e1, e2⟩, ?_, ?_⟩
  · rw [← e1, ← e2, qsq_smul]; positivity
  · rw [← e1, ← e2, qsq_smul, turnMat_smul, mul_smul, hR]

theorem inChart_zero {q₀ : ℝ} {u : Fin 3 → ℝ} (h : 0 < qsq q₀ u) (hu : ∀ i, |u i| ≤ |q₀|) {C : ℕ} (hC : 0 < C) : InChart C q₀ u := by
  have h0 : q₀ ≠ 0 := by
    rintro rfl
    have : u = 0 := funext fun i => abs_nonpos_iff.mp ((hu i).trans_eq abs_zero)
    simp [this, qsq] at h
  have b : ∀ i, |q₀⁻¹ * u i| ≤ 1 := fun i => by rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_one]; exact hu i
  exact ⟨q₀⁻¹, inv_ne_zero h0, 0, hC, _, _, _, b 0, b 1, b 2, inv_mul_cancel₀ h0, by funext i; fin_cases i <;> rfl⟩

/-- Each quaternion is in one of the four charts. -/
theorem inChart_four {q₀ : ℝ} {u : Fin 3 → ℝ} (h : 0 < qsq q₀ u) : InChart 4 q₀ u := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |u i|
  rcases le_total |u i| |q₀| with h1 | h1
  · exact inChart_zero h (fun j => (hi j).trans h1) (by norm_num)
  have h0 : u i ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h1
    have : u = 0 := funext fun j => abs_nonpos_iff.mp ((hi j).trans_eq (by rw [h0, abs_zero]))
    simp [this, qsq, abs_nonpos_iff.mp h1] at h
  have b : ∀ {x}, |x| ≤ |u i| → |(u i)⁻¹ * x| ≤ 1 := fun h => by rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_one]; exact h
  refine ⟨(u i)⁻¹, inv_ne_zero h0, ?_⟩
  fin_cases i
  · exact ⟨1, by norm_num, _, _, _, b h1, b (hi 1), b (hi 2), rfl, by funext j; fin_cases j; exacts [inv_mul_cancel₀ h0, rfl, rfl]⟩
  · exact ⟨2, by norm_num, _, _, _, b (hi 0), b h1, b (hi 2), rfl, by funext j; fin_cases j; exacts [rfl, inv_mul_cancel₀ h0, rfl]⟩
  · exact ⟨3, by norm_num, _, _, _, b (hi 0), b (hi 1), b h1, rfl, by funext j; fin_cases j; exacts [rfl, rfl, inv_mul_cancel₀ h0]⟩

end Compact

end
