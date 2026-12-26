module

public import Compact.Shadow

@[expose] public section

/-!
# A quaternion for a rotation

The quaternion of a rotation is a row of `4 q qᵀ`, whose entries are linear in the rotation (`quatK`). `exists_quaternion` scales it so that its largest coordinate is 1: this
gives the four charts.
-/

namespace Compact

open scoped Matrix

/-- The matrix of `turn q₀ u`. -/
def turnMat (q₀ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q₀ ^ 2 + u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2, 2 * (u 0 * u 1 - q₀ * u 2), 2 * (u 0 * u 2 + q₀ * u 1);
     2 * (u 0 * u 1 + q₀ * u 2), q₀ ^ 2 - u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2, 2 * (u 1 * u 2 - q₀ * u 0);
     2 * (u 0 * u 2 - q₀ * u 1), 2 * (u 1 * u 2 + q₀ * u 0), q₀ ^ 2 - u 0 ^ 2 - u 1 ^ 2 + u 2 ^ 2]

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

/-- A quaternion for a rotation, scaled so that its largest coordinate is `1`. -/
theorem exists_quaternion (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • R = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  have hK := quatK_mul hR
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => quatK R c c
  have hsum : quatK R 0 0 + quatK R 1 1 + quatK R 2 2 + quatK R 3 3 = 4 := by simp [quatK]; ring
  have hpos : 0 < quatK R c c := by linarith [hc 0, hc 1, hc 2, hc 3]
  -- the row `c`, scaled
  set k := quatK R c c with hk
  obtain ⟨q, hq⟩ : ∃ q : Fin 4 → ℝ, ∀ i, q i = quatK R c i / k := ⟨_, fun _ => rfl⟩
  have hqq : ∀ i j, q i * q j = quatK R i j / k := fun i j => by
    rw [hq, hq, div_mul_div_comm, ← hK, mul_div_mul_left _ _ hpos.ne']
  have hqc : q c = 1 := by rw [hq, div_self hpos.ne']
  have hq1 : ∀ i, |q i| ≤ 1 := fun i => by
    rw [← sq_le_one_iff_abs_le_one, sq, hqq]
    exact div_le_one_of_le₀ (hc i) hpos.le
  have hu : ∀ u : Fin 3 → ℝ, u = ![q 1, q 2, q 3] → 0 < qsq (q 0) u ∧ qsq (q 0) u • R = turnMat (q 0) u := by
    rintro u rfl
    have e : qsq (q 0) ![q 1, q 2, q 3] = 4 / k := by
      simp only [qsq, dotProduct, Fin.sum_univ_three, sq]
      simp [hqq, ← add_div, ← add_assoc, hsum]
    refine ⟨e ▸ by positivity, ?_⟩
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turnMat, sq, hqq] <;> simp [quatK] <;> ring
  have fin : ∀ c' < 4, ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → tq c' 1 x y z = q 0 → uv c' 1 x y z = ![q 1, q 2, q 3] →
      ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
        qsq (tq c 1 x y z) (uv c 1 x y z) • R = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
    intro c' hc' x y z hx hy hz h1 h2
    exact ⟨c', hc', x, y, z, hx, hy, hz, by rw [h1]; exact (hu _ h2).1, by rw [h1]; exact (hu _ h2).2⟩
  fin_cases c
  · exact fin 0 (by norm_num) _ _ _ (hq1 1) (hq1 2) (hq1 3) hqc.symm (by funext i; fin_cases i <;> rfl)
  · exact fin 1 (by norm_num) _ _ _ (hq1 0) (hq1 2) (hq1 3) rfl (by funext i; fin_cases i; exacts [hqc.symm, rfl, rfl])
  · exact fin 2 (by norm_num) _ _ _ (hq1 1) (hq1 0) (hq1 3) rfl (by funext i; fin_cases i; exacts [rfl, hqc.symm, rfl])
  · exact fin 3 (by norm_num) _ _ _ (hq1 1) (hq1 2) (hq1 0) rfl (by funext i; fin_cases i; exacts [rfl, rfl, hqc.symm])

end Compact

end
