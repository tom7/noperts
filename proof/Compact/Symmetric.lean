module

public import Compact.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# The reduction for solids with symmetries

Let all permutations of the coordinates be symmetries of the vertices (`Symmetric`). Then each pose is equivalent to one in the domain of the checker (`exists_pose`):

* a permutation of the coordinates and a factor bring the view into the form `(1, p, q)` with `q ≤ p`;
* the group `S₃` acts on the relative rotations at a fixed view `n` by `R ↦ S^σ R P_σ`, where `P_σ` is the permutation matrix and `S^σ` is the reflection along `n` for odd
  `σ`, otherwise `1` (`act`). This changes neither the inequalities nor the determinant, and the element of the orbit with the largest trace lies in `Cell`;
* a quaternion for it whose largest coordinate is 1.
-/

namespace Compact

open scoped Matrix

variable {J J' : Type*} {V : J → Fin 3 → ℝ} {r : ℝ → ℝ → Prop}

/-- The coordinate permutations permute the vertices. -/
def Symmetric (V : J → Fin 3 → ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin 3)) (i : J), ∃ i', V i ∘ σ = V i'

theorem Solid.Symmetric.vert {P : Solid} (h : P.Symmetric) : Compact.Symmetric P.vert := by
  intro σ i
  have ne : ∀ {k l : Fin 3}, k ≠ l → σ k ≠ σ l := fun hkl => σ.injective.ne hkl
  obtain ⟨i', hi⟩ := List.mem_iff_get.mp (h P.pts[i] (List.getElem_mem _) (σ 0) (σ 1) (σ 2) (ne (by decide)) (ne (by decide)) (ne (by decide)))
  refine ⟨i', funext fun k => ?_⟩
  have e : P.vert i' = vec (coord (σ 0) P.pts[i], coord (σ 1) P.pts[i], coord (σ 2) P.pts[i]) := congrArg vec hi
  rw [e, Function.comp_apply, Solid.vert, vec_apply]
  fin_cases k <;> rfl

/-! ### Operations that respect the inequalities -/

theorem InsideM.smul {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) {c : ℝ} (hc : c ≠ 0) : InsideM r V (c • n) R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd => h d ?_⟩
  rw [dotProduct_smul, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hc

/-- Only the set of the vertices matters. -/
theorem InsideM.congr {V' : J' → Fin 3 → ℝ} (h1 : ∀ i', ∃ i, V i = V' i') (h2 : ∀ i, ∃ i', V' i' = V i) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : InsideM r V n R) : InsideM r V' n R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i' => ?_⟩
  obtain ⟨i, hi⟩ := h1 i'
  obtain ⟨j, hj⟩ := h d hd hd0 i
  obtain ⟨j', hj'⟩ := h2 j
  exact ⟨j', by rw [← hi, hj']; exact hj⟩

/-- Permute the coordinates of everything. -/
theorem InsideM.perm {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) (σ : Equiv.Perm (Fin 3)) :
    InsideM r (fun j => V j ∘ σ) (n ∘ σ) (R.submatrix σ σ) := by
  obtain ⟨τ, h⟩ := h
  have hdot : ∀ d x : Fin 3 → ℝ, d ⬝ᵥ (x ∘ σ) = (d ∘ σ.symm) ⬝ᵥ x := by
    intro d x
    simp only [dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  refine ⟨τ ∘ σ, fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := h (d ∘ σ.symm) (by rw [← hdot, hd]) (fun h0 => hd0 (by
    funext k; simpa using congrFun h0 (σ k))) i
  refine ⟨j, ?_⟩
  have e : R.submatrix σ σ *ᵥ (V i ∘ σ) = (R *ᵥ V i) ∘ σ := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  rw [e, hdot, hdot, hdot]
  exact hj

theorem submatrix_mem {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    R.submatrix σ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR ⊢
  refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self]; exact hR.2⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hR.1, Matrix.submatrix_one_equiv]

/-- The reflection along `n`. -/
noncomputable def refl (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 / (n ⬝ᵥ n)) • Matrix.vecMulVec n n

/-- The left factor in the action of `S₃`: a reflection for odd permutations. -/
noncomputable def lfac (n : Fin 3 → ℝ) (e : ℤˣ) : Matrix (Fin 3) (Fin 3) ℝ := if e = 1 then 1 else refl n

/-- The action of `S₃` on the relative rotations at the view `n`. -/
noncomputable def act (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  lfac n σ.sign * R * σ.permMatrix ℝ

theorem refl_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : refl n * refl n = 1 := by
  have h : Matrix.vecMulVec n n * Matrix.vecMulVec n n = (n ⬝ᵥ n) • Matrix.vecMulVec n n := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  simp only [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
  rw [div_mul_cancel₀ _ hn]
  module

theorem lfac_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (e e' : ℤˣ) : lfac n e * lfac n e' = lfac n (e' * e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [lfac, refl_mul_self hn]

theorem act_act {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (σ τ : Equiv.Perm (Fin 3)) :
    act n (act n R σ) τ = act n R (τ * σ) := by
  simp only [act, map_mul, mul_comm τ.sign, ← lfac_mul hn, Matrix.permMatrix_mul, Matrix.mul_assoc]

theorem refl_transpose (n : Fin 3 → ℝ) : (refl n)ᵀ = refl n := by
  simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

theorem det_refl {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : (refl n).det = -1 := by
  have h : ∀ c : ℝ, (1 - c • Matrix.vecMulVec n n).det = 1 - c * (n ⬝ᵥ n) := by
    intro c
    rw [Matrix.det_fin_three]
    simp [Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [refl, h, div_mul_cancel₀ _ hn]
  norm_num

theorem act_mem {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    act n R σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
  have hP : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]; simp
  have hS : refl n ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, refl_transpose, refl_mul_self hn]
  unfold act lfac
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hR.1) hP, ?_⟩
  · split_ifs
    exacts [Submonoid.one_mem _, hS]
  · rw [Matrix.det_mul, Matrix.det_mul, hR.2, Matrix.det_permutation]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h, det_refl hn]

theorem InsideM.act (hV : Symmetric V) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) (σ : Equiv.Perm (Fin 3)) : InsideM r V n (act n R σ) := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := hV σ i
  have e : ∀ x, d ⬝ᵥ (lfac n σ.sign *ᵥ x) = d ⬝ᵥ x := by
    intro x
    unfold lfac
    split_ifs
    · rw [Matrix.one_mulVec]
    · simp [refl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, hd]
  rw [Compact.act, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, hi']
  exact h d hd hd0 i'

/-- Some element of the orbit has the largest trace. -/
theorem exists_act_max {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ σ, ∀ τ, (Compact.act n (Compact.act n R σ) τ).trace ≤ (Compact.act n R σ).trace := by
  obtain ⟨σ, h⟩ := Finite.exists_max fun σ => (Compact.act n R σ).trace
  exact ⟨σ, fun τ => act_act hn R σ τ ▸ h _⟩

/-- Each view has the form `(1, p, q)` with `-1 ≤ q ≤ p ≤ 1`, up to a permutation of the coordinates and a factor. -/
theorem exists_view_form (n : Fin 3 → ℝ) (hn : n ≠ 0) : ∃ (σ : Equiv.Perm (Fin 3)) (c p q : ℝ),
    c ≠ 0 ∧ -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ c • (n ∘ σ) = ![1, p, q] := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |n i|
  have h0 : n i ≠ 0 := by
    intro h
    apply hn
    funext k
    have := hi k
    rw [h, abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hb : ∀ k, -1 ≤ (n i)⁻¹ * n k ∧ (n i)⁻¹ * n k ≤ 1 := by
    intro k
    rw [← abs_le, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_one]
    exact hi k
  have key : ∀ σ : Equiv.Perm (Fin 3), σ 0 = i → (n i)⁻¹ * n (σ 2) ≤ (n i)⁻¹ * n (σ 1) →
      ∃ (σ : Equiv.Perm (Fin 3)) (c p q : ℝ), c ≠ 0 ∧ -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ c • (n ∘ σ) = ![1, p, q] := by
    intro σ h1 h2
    refine ⟨σ, (n i)⁻¹, _, _, inv_ne_zero h0, (hb (σ 2)).1, h2, (hb (σ 1)).2, ?_⟩
    funext k
    fin_cases k <;> simp [h1, h0]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i := ⟨Equiv.swap 0 i, by simp⟩
  rcases le_total ((n i)⁻¹ * n (σ 2)) ((n i)⁻¹ * n (σ 1)) with h | h
  · exact key σ hσ h
  · exact key ((Equiv.swap (1 : Fin 3) 2).trans σ) (by simp [Equiv.swap_apply_of_ne_of_ne, hσ]) (by simpa using h)

/-! ### The cell -/

theorem trace_mul_permMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    (A * σ.permMatrix ℝ).trace = ∑ j, A (σ j) j := by
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- The largest trace in the orbit, in terms of the quaternion. -/
theorem cell_of_act_max {n : Fin 3 → ℝ} (hn : 0 < n ⬝ᵥ n) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ τ, (act n R τ).trace ≤ R.trace) {q₀ : ℝ} {u : Fin 3 → ℝ} (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) :
    Cell n q₀ u := by
  have h' : ∀ τ : Equiv.Perm (Fin 3), ∑ j, (lfac n τ.sign * turnMat q₀ u) (τ j) j ≤ (turnMat q₀ u).trace := by
    intro τ
    rw [← trace_mul_permMatrix, ← hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    exact mul_le_mul_of_nonneg_left (h τ) hq.le
  have ht : (turnMat q₀ u).trace = 4 * q₀ ^ 2 - qsq q₀ u := by
    simp [turnMat, Matrix.trace, Fin.sum_univ_three, qsq, dotProduct]; ring
  constructor
  · have e1 := h' (finRotate 3)
    have e2 := h' (finRotate 3).symm
    rw [ht, Fin.sum_univ_three] at e1 e2
    rw [show (finRotate 3).sign = 1 by decide, show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide,
      show finRotate 3 2 = 0 by decide] at e1
    rw [show Equiv.Perm.sign (finRotate 3).symm = 1 by decide, show (finRotate 3).symm 0 = 2 by decide,
      show (finRotate 3).symm 1 = 0 by decide, show (finRotate 3).symm 2 = 1 by decide] at e2
    simp [lfac, turnMat, qsq, dotProduct, Fin.sum_univ_three] at e1 e2
    have k1 : (|q₀| + |u 0 + u 1 + u 2|) ^ 2 ≤ (2 * |q₀|) ^ 2 := by
      rw [add_sq, mul_pow, sq_abs, sq_abs, mul_assoc, ← abs_mul]
      rcases abs_cases (q₀ * (u 0 + u 1 + u 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    linarith [(abs_le_of_sq_le_sq' k1 (by positivity)).2]
  · intro k
    have e := h' (Equiv.swap (k + 1) (k + 2))
    have key : (∑ j, (lfac n (Equiv.swap (k + 1) (k + 2)).sign * turnMat q₀ u) (Equiv.swap (k + 1) (k + 2) j) j) * (n ⬝ᵥ n) =
        2 * (q₀ * (n ⬝ᵥ mir k) + u ⬝ᵥ (mir k ⨯₃ n)) ^ 2 - qsq q₀ u * (n ⬝ᵥ n) := by
      have hs : lfac n (Equiv.swap (k + 1) (k + 2)).sign = refl n := by
        rw [Equiv.Perm.sign_swap ((by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k)]; simp [lfac]
      have hm : ∀ i j, (refl n * turnMat q₀ u) i j * (n ⬝ᵥ n) =
          (n ⬝ᵥ n) * turnMat q₀ u i j - 2 * n i * (n 0 * turnMat q₀ u 0 j + n 1 * turnMat q₀ u 1 j + n 2 * turnMat q₀ u 2 j) := by
        intro i j
        rw [refl, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
        simp only [Matrix.vecMulVec_apply, Fin.sum_univ_three, smul_eq_mul]
        field_simp
      rw [hs, Finset.sum_mul]
      simp only [hm, Fin.sum_univ_three]
      fin_cases k <;> simp [turnMat, mir, crossProduct, qsq, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def] <;> ring
    have e' := mul_le_mul_of_nonneg_right e hn.le
    rw [key, ht] at e'
    linarith

/-! ### The reduction -/

/-- **Each pose is equivalent to one in the domain of the checker.** The relative rotation there is `act ![1, p, q] (R.submatrix σ σ) τ`. -/
theorem exists_pose (hV : Symmetric V) (hr : Homogeneous r) {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h : InsideM r V n R) :
    ∃ (σ τ : Equiv.Perm (Fin 3)) (p q : ℝ), -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
      Cell ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧ Inside r V ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • act ![1, p, q] (R.submatrix σ σ) τ = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  obtain ⟨σ, l, p, q, hl, hq, hqp, hp, hv⟩ := exists_view_form n hn
  have h1 := ((h.perm σ).congr (V' := V) (fun i => (hV σ.symm i).imp fun i' e => by rw [← e]; funext k; simp) (fun i => (hV σ i).imp fun _ e => e.symm)).smul hl
  rw [hv] at h1
  have hn2 : 0 < (![1, p, q] : Fin 3 → ℝ) ⬝ᵥ ![1, p, q] := by
    simp [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg p, mul_self_nonneg q]
  obtain ⟨τ, hmax⟩ := exists_act_max hn2.ne' (R.submatrix σ σ)
  obtain ⟨c, hc4, x, y, z, hx, hy, hz, hpos, hQ⟩ := exists_quaternion _ (act_mem hn2.ne' (submatrix_mem hR σ) τ)
  exact ⟨σ, τ, p, q, hq, hqp, hp, c, hc4, x, y, z, hx, hy, hz, cell_of_act_max hn2 hmax hpos hQ, (h1.act hV τ).inside hr hpos hQ, hQ⟩

end Compact

end
