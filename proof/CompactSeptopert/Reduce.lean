module

public import CompactSeptopert.Defs
public import SeptopertM18.Cell
public import Pipeline.CayleyAtlas
public import Pipeline.CapBridge
public import Rupert.Equivalences.RupertEquivRupertSet
public import Nopert

@[expose] public section

/-!
# The reduction

`not_isRupert_of_allGood`: if `Good` holds for the representatives in `AllGood`, the Septopert is not Rupert.

The steps, for a pose with the outer rotation `O` and the relative rotation `R`: the support inequalities of the pose, pulled
back to the body frame (`PassageM`, `passageM_of_rupertPose`); a permutation of the coordinates and a rescaling that bring the
view into the form `(1, p, q)`; the choice of the representative of `R` with the largest trace (`exists_c3v_reduction`); and
a quaternion for it whose largest coordinate is `1`.
-/

namespace CompactSeptopert

open scoped Matrix RealInnerProductSpace
open Noperts Noperts.Pipeline

/-- `Passage` for a rotation matrix. -/
def PassageM (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ τ : Fin 3 → ℝ, ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → ∀ i, ∃ j, d ⬝ᵥ (R *ᵥ vR i) + d ⬝ᵥ τ < d ⬝ᵥ vR j

/-- The vertices as points of Euclidean space. -/
noncomputable def verts : Finset ℝ³ := Finset.univ.image fun i : Fin 7 => WithLp.toLp 2 (vR i)

theorem inner_toLp (a b : Fin 3 → ℝ) : ⟪(WithLp.toLp 2 a : ℝ³), WithLp.toLp 2 b⟫ = a ⬝ᵥ b := by
  rw [inner_euc3]; simp [dotProduct, Fin.sum_univ_three]

/-- A linear functional on the hull is at most its largest value on the vertices. -/
theorem exists_vertex_ge (d : Fin 3 → ℝ) : ∃ j, ∀ v ∈ convexHull ℝ (verts : Set ℝ³), ⟪(WithLp.toLp 2 d : ℝ³), v⟫ ≤ d ⬝ᵥ vR j := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin 7 => d ⬝ᵥ vR j
  refine ⟨j, fun v hv => ?_⟩
  have hc : Convex ℝ {v : ℝ³ | ⟪(WithLp.toLp 2 d : ℝ³), v⟫ ≤ d ⬝ᵥ vR j} :=
    convex_halfSpace_le ⟨fun x y => inner_add_right _ x y, fun c x => by simp [inner_smul_right]⟩ _
  refine convexHull_min ?_ hc hv
  intro w hw
  simp only [verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
  obtain ⟨i, rfl⟩ := hw
  rw [Set.mem_ofPred_eq, inner_toLp]
  exact hj i

theorem passageM_of_rupertPose (p : MatrixPose) (h : RupertPose p (convexHull ℝ (verts : Set ℝ³))) :
    PassageM p.view p.relativeRotation := by
  set O := p.outerRot.val with hOdef
  have hO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp p.outerRot.property.1
  have hO' : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp p.outerRot.property.1
  refine ⟨Oᵀ *ᵥ WithLp.ofLp (inject_xy p.innerOffset), fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := exists_vertex_ge d
  refine ⟨j, ?_⟩
  set D : ℝ³ := WithLp.toLp 2 d with hD
  have hview : (O.toEuclideanLin D) 2 = 0 := by
    have : (O.toEuclideanLin D) 2 = d ⬝ᵥ p.view := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, MatrixPose.view, D, O, Fin.sum_univ_three, mul_comm]
    rw [this, hd]
  set n := proj_xyL (O.toEuclideanLin D) with hn
  have hproj : ∀ v : ℝ³, ⟪n, proj_xyL (O.toEuclideanLin v)⟫ = ⟪D, v⟫ := by
    intro v
    rw [hn, inner_proj_xyL, inner_orth O hO, hview, zero_mul, sub_zero]
  have hn0 : n ≠ 0 := by
    intro h0
    have h1 := hproj D
    rw [← hn, h0, inner_zero_left] at h1
    exact hd0 (by simpa [D] using inner_self_eq_zero.mp h1.symm)
  have hmem : WithLp.toLp 2 (vR i) ∈ convexHull ℝ (verts : Set ℝ³) :=
    subset_convexHull ℝ _ (by simp [verts])
  have hin := h (subset_closure ⟨_, hmem, rfl⟩)
  have hlt := inner_lt_of_mem_interior hn0 (M := d ⬝ᵥ vR j) (by
    rintro y ⟨v, hv, rfl⟩
    exact (hproj v).le.trans (hj v hv)) hin
  refine lt_of_eq_of_lt ?_ hlt
  -- the inner point, pulled back by the outer rotation
  have hback : PoseLike.inner p (WithLp.toLp 2 (vR i)) =
      O.toEuclideanLin (WithLp.toLp 2 (p.relativeRotation *ᵥ vR i + Oᵀ *ᵥ WithLp.ofLp (inject_xy p.innerOffset))) := by
    rw [MatrixPose.inner_apply]
    ext k
    simp only [Matrix.toLpLin_apply, MatrixPose.relativeRotation, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, PiLp.add_apply, Pi.add_apply]
    rw [← hOdef, hO', Matrix.one_mul, Matrix.one_mulVec]
  rw [hback, hproj, hD, inner_toLp, dotProduct_add]

/-! ### Symmetries of `PassageM` -/

theorem PassageM.smul {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) {c : ℝ} (hc : c ≠ 0) :
    PassageM (c • n) R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd => h d ?_⟩
  rw [dotProduct_smul, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hc

/-- The coordinate permutations permute the vertices. -/
theorem exists_vertex_perm (σ : Equiv.Perm (Fin 3)) (i : Fin 7) : ∃ i', vR i ∘ σ = vR i' := by
  have h : ∀ σ : Equiv.Perm (Fin 3), ∀ i : Fin 7, ∃ i', ∀ k, V i (σ k) = V i' k := by decide
  obtain ⟨i', hi⟩ := h σ i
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

theorem PassageM.mul_perm {n : Fin 3 → ℝ} {R C : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R)
    (hC : ∀ i, ∃ i', C *ᵥ vR i = vR i') : PassageM n (R * C) := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := hC i
  rw [← Matrix.mulVec_mulVec, hi']
  exact h d hd hd0 i'

theorem c3Mat_vertex (k : Fin 3) (i : Fin 7) : ∃ i', SeptopertM18.c3Mat k *ᵥ vR i = vR i' := by
  have h : ∀ k : Fin 3, ∀ i : Fin 7, ∃ i', ∀ l, V i (l + k) = V i' l := by decide
  obtain ⟨i', hi⟩ := h k i
  refine ⟨i', funext fun l => ?_⟩
  have hl := hi l
  simp only [vR]
  rw [← hl]
  fin_cases k <;> fin_cases l <;> simp [SeptopertM18.c3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vR, Matrix.one_apply]

theorem mirrorMat_vertex (k : Fin 3) (i : Fin 7) : ∃ i', SeptopertM18.mirrorMat k *ᵥ vR i = vR i' := by
  have h : ∀ k : Fin 3, ∀ i : Fin 7, ∃ i', ∀ l, V i (k + k - l) = V i' l := by decide
  obtain ⟨i', hi⟩ := h k i
  refine ⟨i', funext fun l => ?_⟩
  have hl := hi l
  simp only [vR]
  rw [← hl]
  fin_cases k <;> fin_cases l <;> simp [SeptopertM18.mirrorMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vR] <;> rfl

/-- The half-turn about the view is `-1` on the directions perpendicular to it. -/
theorem dot_halfTurnMat {n d : Fin 3 → ℝ} (hd : d ⬝ᵥ n = 0) (x : Fin 3 → ℝ) : d ⬝ᵥ (halfTurnMat n *ᵥ x) = -(d ⬝ᵥ x) := by
  have e : halfTurnMat n *ᵥ x = (2 * (n ⬝ᵥ x) / ∑ k, n k ^ 2) • n - x := by
    funext i
    simp only [halfTurnMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> ring
  rw [e, dotProduct_sub, dotProduct_smul, hd, smul_zero, zero_sub]

theorem PassageM.tie {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : PassageM n R) (k : Fin 3) :
    PassageM n (halfTurnMat n * R * SeptopertM18.mirrorQMat k) := by
  obtain ⟨τ, h⟩ := h.mul_perm (mirrorMat_vertex k)
  refine ⟨τ, fun d hd hd0 i => ?_⟩
  have e : d ⬝ᵥ ((halfTurnMat n * R * SeptopertM18.mirrorQMat k) *ᵥ vR i) =
      d ⬝ᵥ ((R * SeptopertM18.mirrorMat k) *ᵥ vR i) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_halfTurnMat hd, SeptopertM18.mirrorQMat, Matrix.mul_neg,
      Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  rw [e]
  exact h d hd hd0 i

/-! ### The view -/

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

/-- The cell of `Cell.lean` in terms of the quaternion. -/
theorem cell_of_inC3vCell {n : Fin 3 → ℝ} (hn : 0 < n ⬝ᵥ n) {R : Matrix (Fin 3) (Fin 3) ℝ} (h : SeptopertM18.InC3vCell n R)
    {q₀ : ℝ} {u : Fin 3 → ℝ} (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) : Cell n q₀ u := by
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ k, Matrix.trace (turnMat q₀ u * SeptopertM18.c3Mat k) ≤ Matrix.trace (turnMat q₀ u) := by
    intro k
    rw [← hR, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    exact mul_le_mul_of_nonneg_left (h1 k) hq.le
  have h2' : ∀ k, Matrix.trace (halfTurnMat n * turnMat q₀ u * SeptopertM18.mirrorQMat k) ≤ Matrix.trace (turnMat q₀ u) := by
    intro k
    rw [← hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    exact mul_le_mul_of_nonneg_left (h2 k) hq.le
  constructor
  · have e1 := h1' 1
    have e2 := h1' 2
    simp [turnMat, SeptopertM18.c3Mat, Matrix.trace, Fin.sum_univ_three] at e1 e2
    have k1 : (|q₀| + |u 0 + u 1 + u 2|) ^ 2 ≤ (2 * |q₀|) ^ 2 := by
      rw [add_sq, mul_pow, sq_abs, sq_abs, mul_assoc, ← abs_mul]
      rcases abs_cases (q₀ * (u 0 + u 1 + u 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have := abs_le_of_sq_le_sq' k1 (by positivity)
    linarith [this.2]
  · intro k
    have hs : ∑ k, n k ^ 2 = n ⬝ᵥ n := by simp [dotProduct, sq]
    have e := h2' k
    have key : Matrix.trace (halfTurnMat n * turnMat q₀ u * SeptopertM18.mirrorQMat k) * (n ⬝ᵥ n) =
        2 * (q₀ * (n ⬝ᵥ mir k) + u ⬝ᵥ (mir k ⨯₃ n)) ^ 2 - qsq q₀ u * (n ⬝ᵥ n) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      have hH : halfTurnMat n = (n ⬝ᵥ n)⁻¹ • ((2 : ℝ) • Matrix.vecMulVec n n) - 1 := by
        ext i j
        simp only [halfTurnMat, hs, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
        ring
      rw [hH, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_mul,
        mul_comm _ (n ⬝ᵥ n), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      simp only [dotProduct, Fin.sum_univ_three, qsq, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.smul_apply, Matrix.mul_one]
      fin_cases k <;>
        simp [turnMat, SeptopertM18.mirrorQMat, SeptopertM18.mirrorMat, mir, crossProduct] <;> ring
    have e' := mul_le_mul_of_nonneg_right e hn.le
    rw [key] at e'
    have ht : Matrix.trace (turnMat q₀ u) = 4 * q₀ ^ 2 - qsq q₀ u := by
      simp [turnMat, Matrix.trace, Fin.sum_univ_three, qsq, dotProduct]; ring
    rw [ht] at e'
    linarith

/-- A quaternion for a rotation, scaled so that its largest coordinate is `1`. -/
theorem exists_quaternion (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (f : Fin 3) (a b t s : ℝ), |a| ≤ 1 ∧ |b| ≤ 1 ∧ (t = 1 ∧ |s| ≤ 1 ∨ s = 1 ∧ |t| ≤ 1) ∧
      0 < qsq t (s • ev f a b) ∧ qsq t (s • ev f a b) • R = turnMat t (s • ev f a b) := by
  obtain ⟨chart, x, hx, y, hy, z, hz, -, rfl⟩ := CayleyAtlas.exists_bounded_chart_cayley R hR
  rw [Set.mem_Icc, ← abs_le] at hx hy hz
  have hd := cayleyDenom_ne x y z
  have fin : ∀ (c : CayleyAtlas.ChartIndex) (t : ℝ) (u : Fin 3 → ℝ), qsq t u = cayleyDenom x y z →
      (∀ i j, CayleyAtlas.chartMatrix c i i * (cayleyDenom x y z * cayleyMatrix x y z i j) = turnMat t u i j) →
      0 < qsq t u ∧ qsq t u • (CayleyAtlas.chartMatrix c * cayleyMatrix x y z) = turnMat t u := by
    intro c t u h1 h2
    refine ⟨h1 ▸ cayleyDenom_pos x y z, ?_⟩
    ext i j
    rw [← h2, h1, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_eq_single i]
    · ring
    · intro k _ hk
      simp [CayleyAtlas.chartMatrix, hk.symm]
    · simp
  have hm : ∀ i j, cayleyDenom x y z * cayleyMatrix x y z i j = turnMat 1 ![x, y, z] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cayleyMatrix, turnMat] <;> field_simp
  fin_cases chart
  · -- the quaternion 1 + (x, y, z)
    have main : ∀ (f : Fin 3) (a b s : ℝ), |a| ≤ 1 → |b| ≤ 1 → |s| ≤ 1 → s • ev f a b = ![x, y, z] →
        ∃ (f : Fin 3) (a b t s : ℝ), |a| ≤ 1 ∧ |b| ≤ 1 ∧ (t = 1 ∧ |s| ≤ 1 ∨ s = 1 ∧ |t| ≤ 1) ∧
        0 < qsq t (s • ev f a b) ∧ qsq t (s • ev f a b) • (CayleyAtlas.chartMatrix 0 * cayleyMatrix x y z) =
          turnMat t (s • ev f a b) := by
      intro f a b s ha hb hs h
      refine ⟨f, a, b, 1, s, ha, hb, Or.inl ⟨rfl, hs⟩, ?_⟩
      rw [h]
      refine fin 0 1 _ (by simp [qsq, cayleyDenom, dotProduct, Fin.sum_univ_three]; ring) fun i j => ?_
      rw [hm]; simp [CayleyAtlas.chartMatrix]
    have hdiv : ∀ c d : ℝ, |c| ≤ |d| → |c / d| ≤ 1 := fun c d h => by
      rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg _)
    have hmul : ∀ c d : ℝ, |c| ≤ |d| → d * (c / d) = c := fun c d h => by
      by_cases h0 : d = 0
      · subst h0; rw [abs_zero] at h; simp [abs_eq_zero.mp (le_antisymm h (abs_nonneg _))]
      · field_simp
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => |![x, y, z] i|
    have i0 := hi 0
    have i1 := hi 1
    have i2 := hi 2
    fin_cases i <;> simp at i0 i1 i2
    · exact main 0 (y / x) (z / x) x (hdiv _ _ i1) (hdiv _ _ i2) hx (by simp [ev, hmul _ _ i1, hmul _ _ i2])
    · exact main 1 (z / y) (x / y) y (hdiv _ _ i2) (hdiv _ _ i0) hy (by simp [ev, hmul _ _ i2, hmul _ _ i0])
    · exact main 2 (x / z) (y / z) z (hdiv _ _ i0) (hdiv _ _ i1) hz (by simp [ev, hmul _ _ i0, hmul _ _ i1])
  · refine ⟨0, -z, y, -x, 1, by rwa [abs_neg], hy, Or.inr ⟨rfl, by rwa [abs_neg]⟩, fin 1 _ _ ?_ fun i j => ?_⟩
    · simp [qsq, cayleyDenom, dotProduct, Fin.sum_univ_three, ev]; ring
    · rw [hm]; fin_cases i <;> fin_cases j <;> simp [CayleyAtlas.chartMatrix, turnMat, ev] <;> ring
  · refine ⟨1, -x, z, -y, 1, by rwa [abs_neg], hz, Or.inr ⟨rfl, by rwa [abs_neg]⟩, fin 2 _ _ ?_ fun i j => ?_⟩
    · simp [qsq, cayleyDenom, dotProduct, Fin.sum_univ_three, ev]; ring
    · rw [hm]; fin_cases i <;> fin_cases j <;> simp [CayleyAtlas.chartMatrix, turnMat, ev] <;> ring
  · refine ⟨2, -y, x, -z, 1, by rwa [abs_neg], hx, Or.inr ⟨rfl, by rwa [abs_neg]⟩, fin 3 _ _ ?_ fun i j => ?_⟩
    · simp [qsq, cayleyDenom, dotProduct, Fin.sum_univ_three, ev]; ring
    · rw [hm]; fin_cases i <;> fin_cases j <;> simp [CayleyAtlas.chartMatrix, turnMat, ev] <;> ring

/-! ### The theorem -/

theorem halfTurnMat_mem {n : Fin 3 → ℝ} (hn : ∑ k, n k ^ 2 ≠ 0) :
    halfTurnMat n ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · have : (halfTurnMat n)ᵀ = halfTurnMat n := by
      ext i j
      simp only [Matrix.transpose_apply, halfTurnMat, eq_comm (a := i)]
      ring
    rw [this]
    exact halfTurnMat_mul_self n hn
  · rw [Matrix.det_fin_three]
    simp only [halfTurnMat, Fin.sum_univ_three] at hn ⊢
    simp
    field_simp
    ring

theorem not_passageM_of_allGood (H : AllGood) (n : Fin 3 → ℝ) (hn : n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ¬ PassageM n R := by
  intro h
  obtain ⟨σ, c, p, q, hc, hq, hqp, hp, hv⟩ := exists_view_form n hn
  have h1 := (h.perm σ).smul hc
  rw [hv] at h1
  have hR1 : R.submatrix σ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR ⊢
    refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self]; exact hR.2⟩
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hR.1, Matrix.submatrix_one_equiv]
  have hn2 : 0 < (![1, p, q] : Fin 3 → ℝ) ⬝ᵥ ![1, p, q] := by
    simp [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg p, mul_self_nonneg q]
  have hs : ∑ k, (![1, p, q] : Fin 3 → ℝ) k ^ 2 ≠ 0 := by
    have : ∑ k, (![1, p, q] : Fin 3 → ℝ) k ^ 2 = (![1, p, q] : Fin 3 → ℝ) ⬝ᵥ ![1, p, q] := by simp [dotProduct, sq]
    rw [this]; exact hn2.ne'
  obtain ⟨b, j, hcell⟩ := SeptopertM18.exists_c3v_reduction ![1, p, q] hs (R.submatrix σ σ)
  obtain ⟨h2, hR2⟩ : PassageM ![1, p, q] (SeptopertM18.c3vCandidate ![1, p, q] (R.submatrix σ σ) b j) ∧
      SeptopertM18.c3vCandidate ![1, p, q] (R.submatrix σ σ) b j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    cases b
    · exact ⟨h1.mul_perm (c3Mat_vertex j), Submonoid.mul_mem _ hR1 (SeptopertM18.c3Mat_mem j)⟩
    · exact ⟨h1.tie j, Submonoid.mul_mem _ (Submonoid.mul_mem _ (halfTurnMat_mem hs) hR1) (SeptopertM18.mirrorQMat_mem j)⟩
  obtain ⟨f, a, b', t, s, ha, hb, hts, hpos, hQ⟩ := exists_quaternion _ hR2
  exact H p q hq hqp hp f a b' t s ha hb hts (cell_of_inC3vCell hn2 hcell hpos hQ) (Passage.of_passageM h2 hpos hQ)

/-- If the representatives in `AllGood` are not passages, the Septopert is not Rupert. -/
theorem not_isRupert_of_allGood (H : AllGood) : ¬ IsRupert verts := by
  intro hr
  obtain ⟨inner, innerSO3, offset, outer, outerSO3, hshadow⟩ := (rupert_iff_rupert_set verts).mp hr
  let p : MatrixPose := MatrixPose.mk ⟨inner, innerSO3⟩ ⟨outer, outerSO3⟩ offset
  have hp : RupertPose p (convexHull ℝ (verts : Set ℝ³)) := by
    change closure (innerShadow p _) ⊆ interior (outerShadow p _)
    rw [p.inner_shadow_lemma, outerShadow]
    repeat rw [← proj_xy_eq_proj_xyL]
    exact hshadow
  refine not_passageM_of_allGood H p.view ?_ p.relativeRotation (Noperts.Atlas.MatrixPose.relativeRotation_mem_SO3 p)
    (passageM_of_rupertPose p hp)
  intro h0
  have := view_sq_sum p
  rw [h0] at this
  simp at this

theorem not_coplanar_verts : ¬ Coplanar ℝ (verts : Set ℝ³) := by
  refine not_coplanar_of_det3_ne_zero (a := WithLp.toLp 2 (vR 0)) (b := WithLp.toLp 2 (vR 1)) (c := WithLp.toLp 2 (vR 2))
    (d := WithLp.toLp 2 (vR 6)) (by simp [verts]) (by simp [verts]) (by simp [verts]) (by simp [verts]) ?_
  simp [det3, Matrix.det_fin_three, vR, V]
  norm_num

/-- If the representatives in `AllGood` are not passages, the Septopert is a nopert. -/
theorem isNopert_of_allGood (H : AllGood) : IsNopert verts := ⟨not_coplanar_verts, not_isRupert_of_allGood H⟩

end CompactSeptopert

end
