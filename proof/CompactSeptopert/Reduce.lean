module

public import CompactSeptopert.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Nopert

@[expose] public section

/-!
# The reduction

`not_isRupert_of_allGood`: if `Good` holds for the representatives in `AllGood`, the solid is not Rupert.
This file needs only Mathlib and the definitions of `IsRupert` and `IsNopert`.

The steps, for rotations `I`, `O` and an offset with the Rupert property:
* the support inequalities, pulled back to the body frame of the outer copy (`PassageM`, `passageM_of_shadow`); the view is the
  third row of `O`, the relative rotation is `Oᵀ I`;
* a permutation of the coordinates and a rescaling that bring the view into the form `(1, p, q)`;
* the group `S₃` acts on the relative rotations at a fixed view `n` by `R ↦ S^σ R P_σ`, where `P_σ` is the permutation matrix and
  `S^σ` is the reflection along `n` for odd `σ`, otherwise `1` (`act`). This changes neither passages nor the determinant, and
  the element of the orbit with the largest trace lies in `Cell`;
* a quaternion for it whose largest coordinate is `1`: a row of `4 q qᵀ`, whose entries are linear in the rotation (`quatK`).
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

open scoped Matrix

variable [S : Solid]

/-- `Passage` for a rotation matrix. -/
def PassageM (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ τ : Fin 3 → ℝ, ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → ∀ i, ∃ j, d ⬝ᵥ (R *ᵥ vR i) + d ⬝ᵥ τ < d ⬝ᵥ vR j

/-- The vertices as points of Euclidean space. -/
noncomputable def verts : Finset ℝ³ := Finset.univ.image fun i : Fin 7 => WithLp.toLp 2 (vR i)

/-- Each linear functional has its maximum over the hull at a vertex. -/
theorem exists_vertex_ge (d : Fin 3 → ℝ) : ∃ j, ∀ v ∈ convexHull ℝ (verts : Set ℝ³), d ⬝ᵥ WithLp.ofLp v ≤ d ⬝ᵥ vR j := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin 7 => d ⬝ᵥ vR j
  refine ⟨j, fun v hv => convexHull_min (t := {v : ℝ³ | d ⬝ᵥ WithLp.ofLp v ≤ d ⬝ᵥ vR j}) ?_ ?_ hv⟩
  · intro w hw
    simp only [verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw
    exact hj i
  · exact convex_halfSpace_le ⟨fun x y => by simp [dotProduct_add], fun c x => by simp [dotProduct_smul]⟩ _

/-- A pose with the Rupert property is a passage. -/
theorem passageM_of_shadow {I O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : {x | ∃ p ∈ convexHull ℝ (verts : Set ℝ³), o + proj_xy (I.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (verts : Set ℝ³), proj_xy (O.toEuclideanLin p) = x}) : PassageM (O 2) (Oᵀ * I) := by
  refine ⟨Oᵀ *ᵥ ![o 0, o 1, 0], fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := exists_vertex_ge d
  refine ⟨j, ?_⟩
  -- the direction in the frame of the projection
  set m := O *ᵥ d with hm
  have hm2 : m 2 = 0 := by rw [← hd, dotProduct_comm]; rfl
  have hback : Oᵀ *ᵥ m = d := by rw [hm, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  have hdot : ∀ x, d ⬝ᵥ (Oᵀ *ᵥ x) = m ⬝ᵥ x := fun x => by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hpos : 0 < m 0 ^ 2 + m 1 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hd0 ?_
    have h1 : m = 0 := by
      funext k
      fin_cases k
      · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)] : m 0 ^ 2 = 0)
      · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)] : m 1 ^ 2 = 0)
      · exact hm2
    rw [← hback, h1, Matrix.mulVec_zero]
  -- a little further in this direction there is still a point of the outer shadow
  have hin := h ⟨WithLp.toLp 2 (vR i), subset_convexHull ℝ _ (by simp [verts]), rfl⟩
  set y := o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (vR i))) with hy
  have hc : Continuous fun t : ℝ => y + t • (!₂[m 0, m 1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hev := (hc.tendsto' 0 y (by simp)).eventually (mem_interior_iff_mem_nhds.mp hin)
  obtain ⟨t, ⟨p, hp, hpt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hpt
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hpt
  simp [hy, proj_xy, Matrix.toLpLin_apply] at h0 h1
  have hle := hj p hp
  have e : d ⬝ᵥ WithLp.ofLp p = m ⬝ᵥ (O *ᵥ WithLp.ofLp p) := by rw [← hdot, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  rw [e] at hle
  rw [← Matrix.mulVec_mulVec, hdot, hdot]
  refine lt_of_lt_of_le ?_ hle
  have ht' := mul_pos (Set.mem_Ioi.mp ht) hpos
  simp only [dotProduct, Fin.sum_univ_three, hm2, h0, h1]
  simp
  nlinarith

/-! ### Symmetries of `PassageM` -/

theorem PassageM.smul {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) {c : ℝ} (hc : c ≠ 0) :
    PassageM (c • n) R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd => h d ?_⟩
  rw [dotProduct_smul, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hc

/-- The coordinate permutations permute the vertices. -/
theorem exists_vertex_perm (σ : Equiv.Perm (Fin 3)) (i : Fin 7) : ∃ i', vR i ∘ σ = vR i' := by
  obtain ⟨i', hi⟩ : ∃ i', ∀ k, V i (σ k) = V i' k := by
    -- vertices 0 to 2 have `a` at the place `i`, vertices 3 to 5 have `c` at the place `i - 3`
    have h : ∀ x y : ℤ, ∀ σ : Equiv.Perm (Fin 3), ∀ i k : Fin 3, (if σ k = i then x else y) = if k = σ.symm i then x else y := fun x y σ i k => by
      simp only [Equiv.eq_symm_apply]
    have h0 : ∀ i k : Fin 3, V ⟨i, by omega⟩ k = if k = i then S.a else S.b := fun i k => by fin_cases i <;> fin_cases k <;> rfl
    have h3 : ∀ i k : Fin 3, V ⟨i + 3, by omega⟩ k = if k = i then S.c else S.d := fun i k => by fin_cases i <;> fin_cases k <;> rfl
    have h6 : ∀ k : Fin 3, V 6 k = S.e := fun k => by fin_cases k <;> rfl
    have a0 : ∀ i : Fin 3, ∃ i', ∀ k, V ⟨i, by omega⟩ (σ k) = V i' k := fun i => ⟨⟨σ.symm i, by omega⟩, fun k => by rw [h0, h0]; exact h _ _ σ i k⟩
    have a3 : ∀ i : Fin 3, ∃ i', ∀ k, V ⟨i + 3, by omega⟩ (σ k) = V i' k := fun i => ⟨⟨σ.symm i + 3, by omega⟩, fun k => by rw [h3, h3]; exact h _ _ σ i k⟩
    fin_cases i
    exacts [a0 0, a0 1, a0 2, a3 0, a3 1, a3 2, ⟨6, fun k => by rw [show V ⟨6, _⟩ (σ k) = S.e from h6 _, h6]⟩]
  exact ⟨i', funext fun k => by simp [vR, hi k]⟩

theorem PassageM.perm {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) (σ : Equiv.Perm (Fin 3)) :
    PassageM (n ∘ σ) (R.submatrix σ σ) := by
  obtain ⟨τ, h⟩ := h
  have hdot : ∀ d x : Fin 3 → ℝ, d ⬝ᵥ (x ∘ σ) = (d ∘ σ.symm) ⬝ᵥ x := by
    intro d x
    simp only [dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  refine ⟨τ ∘ σ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := exists_vertex_perm σ.symm i
  obtain ⟨j, hj⟩ := h (d ∘ σ.symm) (by rw [← hdot, hd]) (fun h0 => hd0 (by
    funext k; simpa using congrFun h0 (σ k))) i'
  obtain ⟨j', hj'⟩ := exists_vertex_perm σ j
  refine ⟨j', ?_⟩
  have e : R.submatrix σ σ *ᵥ vR i = (R *ᵥ vR i') ∘ σ := by
    rw [← hi']
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  rw [e, ← hj', hdot, hdot, hdot]
  exact hj

/-- The reflection along `n`. -/
noncomputable def refl (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 / (n ⬝ᵥ n)) • Matrix.vecMulVec n n

/-- The left factor in the action of `S₃`: a reflection for odd permutations. -/
noncomputable def lfac (n : Fin 3 → ℝ) (e : ℤˣ) : Matrix (Fin 3) (Fin 3) ℝ := if e = 1 then 1 else refl n

/-- The action of `S₃` on the relative rotations at the view `n`. -/
noncomputable def act (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  lfac n σ.sign * R * σ.permMatrix ℝ

omit S in
theorem refl_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : refl n * refl n = 1 := by
  have h : Matrix.vecMulVec n n * Matrix.vecMulVec n n = (n ⬝ᵥ n) • Matrix.vecMulVec n n := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  simp only [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
  rw [div_mul_cancel₀ _ hn]
  module

omit S in
theorem lfac_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (e e' : ℤˣ) : lfac n e * lfac n e' = lfac n (e' * e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [lfac, refl_mul_self hn]

omit S in
theorem act_act {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (σ τ : Equiv.Perm (Fin 3)) :
    act n (act n R σ) τ = act n R (τ * σ) := by
  simp only [act, map_mul, mul_comm τ.sign, ← lfac_mul hn, Matrix.permMatrix_mul, Matrix.mul_assoc]

omit S in
theorem refl_transpose (n : Fin 3 → ℝ) : (refl n)ᵀ = refl n := by
  simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

omit S in
theorem det_refl {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : (refl n).det = -1 := by
  have h : ∀ c : ℝ, (1 - c • Matrix.vecMulVec n n).det = 1 - c * (n ⬝ᵥ n) := by
    intro c
    rw [Matrix.det_fin_three]
    simp [Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [refl, h, div_mul_cancel₀ _ hn]
  norm_num

omit S in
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

theorem PassageM.act {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) (σ : Equiv.Perm (Fin 3)) :
    PassageM n (act n R σ) := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := exists_vertex_perm σ i
  have e : ∀ x, d ⬝ᵥ (lfac n σ.sign *ᵥ x) = d ⬝ᵥ x := by
    intro x
    unfold lfac
    split_ifs
    · rw [Matrix.one_mulVec]
    · simp [refl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, hd]
  rw [CompactSeptopert.act, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, hi']
  exact h d hd hd0 i'

omit S in
/-- Some element of the orbit has the largest trace. -/
theorem exists_act_max {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ σ, ∀ τ, (CompactSeptopert.act n (CompactSeptopert.act n R σ) τ).trace ≤ (CompactSeptopert.act n R σ).trace := by
  obtain ⟨σ, h⟩ := Finite.exists_max fun σ => (CompactSeptopert.act n R σ).trace
  exact ⟨σ, fun τ => act_act hn R σ τ ▸ h _⟩

/-! ### The view -/

omit S in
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

/-! ### The quaternion -/

/-- The matrix of `turn q₀ u`. -/
def turnMat (q₀ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q₀ ^ 2 + u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2, 2 * (u 0 * u 1 - q₀ * u 2), 2 * (u 0 * u 2 + q₀ * u 1);
     2 * (u 0 * u 1 + q₀ * u 2), q₀ ^ 2 - u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2, 2 * (u 1 * u 2 - q₀ * u 0);
     2 * (u 0 * u 2 - q₀ * u 1), 2 * (u 1 * u 2 + q₀ * u 0), q₀ ^ 2 - u 0 ^ 2 - u 1 ^ 2 + u 2 ^ 2]

omit S in
theorem turnMat_mulVec (q₀ : ℝ) (u x : Fin 3 → ℝ) : turnMat q₀ u *ᵥ x = turn q₀ u x := by
  funext i
  fin_cases i <;> simp [turnMat, turn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

theorem Passage.of_passageM {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) {q₀ : ℝ} {u : Fin 3 → ℝ}
    (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) : Passage n q₀ u := by
  obtain ⟨τ, h⟩ := h
  refine ⟨qsq q₀ u • τ, fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := h d hd hd0 i
  refine ⟨j, ?_⟩
  rw [← turnMat_mulVec, ← hR, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  exact mul_lt_mul_of_pos_left hj hq

omit S in
theorem trace_mul_permMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    (A * σ.permMatrix ℝ).trace = ∑ j, A (σ j) j := by
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

omit S in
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

/-- The matrix `4 q qᵀ` for the unit quaternion `q` of the rotation `R`; its entries are linear in `R`. -/
def quatK (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + R 0 0 + R 1 1 + R 2 2, R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1;
     R 2 1 - R 1 2, 1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0;
     R 0 2 - R 2 0, R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1;
     R 1 0 - R 0 1, R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2]

omit S in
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

omit S in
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

/-! ### The theorem -/

theorem not_passageM_of_allGood (H : AllGood) (n : Fin 3 → ℝ) (hn : n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ¬ PassageM n R := by
  intro h
  obtain ⟨σ, l, p, q, hl, hq, hqp, hp, hv⟩ := exists_view_form n hn
  have h1 := (h.perm σ).smul hl
  rw [hv] at h1
  have hR1 : R.submatrix σ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR ⊢
    refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self]; exact hR.2⟩
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hR.1, Matrix.submatrix_one_equiv]
  have hn2 : 0 < (![1, p, q] : Fin 3 → ℝ) ⬝ᵥ ![1, p, q] := by
    simp [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg p, mul_self_nonneg q]
  obtain ⟨τ, hmax⟩ := exists_act_max hn2.ne' (R.submatrix σ σ)
  obtain ⟨c, hc4, x, y, z, hx, hy, hz, hpos, hQ⟩ := exists_quaternion _ (act_mem hn2.ne' hR1 τ)
  exact H p q hq hqp hp c hc4 x y z hx hy hz (cell_of_act_max hn2 hmax hpos hQ) (Passage.of_passageM (h1.act τ) hpos hQ)

/-- If the representatives in `AllGood` are not passages, the solid is not Rupert. -/
theorem not_isRupert_of_allGood (H : AllGood) : ¬ IsRupert verts := by
  rintro ⟨I, hI, o, O, hO, h⟩
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  refine not_passageM_of_allGood H (O 2) ?_ (Oᵀ * I) ?_ (passageM_of_shadow h2 h)
  · intro h0
    simpa [Matrix.mul_apply, h0] using congrFun (congrFun h1 2) 2
  · rw [Matrix.mem_specialOrthogonalGroup_iff] at hI hO ⊢
    refine ⟨Submonoid.mul_mem _ ?_ hI.1, by rw [Matrix.det_mul, Matrix.det_transpose, hI.2, hO.2, one_mul]⟩
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose, h2]

theorem not_coplanar_verts : ¬ Coplanar ℝ (verts : Set ℝ³) := by
  refine Noperts.not_coplanar_of_det3_ne_zero (a := WithLp.toLp 2 (vR 0)) (b := WithLp.toLp 2 (vR 1)) (c := WithLp.toLp 2 (vR 2))
    (d := WithLp.toLp 2 (vR 6)) (by simp [verts]) (by simp [verts]) (by simp [verts]) (by simp [verts]) ?_
  have h : ((S.b : ℝ) - S.a) ^ 2 * (S.a + 2 * S.b - 3 * S.e) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ?_)) (sub_ne_zero.mpr ?_)
    · exact_mod_cast S.solid.1.symm
    · exact_mod_cast S.solid.2
  intro h0
  refine h ?_
  simp [Noperts.det3, Matrix.det_fin_three, vR, V] at h0
  first | linear_combination h0 | linear_combination -h0

/-- If the representatives in `AllGood` are not passages, the solid is a nopert. -/
theorem isNopert_of_allGood (H : AllGood) : IsNopert verts := ⟨not_coplanar_verts, not_isRupert_of_allGood H⟩

end CompactSeptopert

end
