module

public import Minimality.Farkas3D
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# B53 Identities (`HT135` / Carbon A203–A204)

We prove the algebraic `(ADJ FORM)` and geometric `(GEOM)` identities for the
`B53` determinant/projection expression, together with the positive-definite
orthogonality corollary and the rank-`≤ 1` vanishing of `G.adjugate`.

Note on sign in the `HT135` prompt:
With `z_i := x_i ⬝ᵥ (G *ᵥ (x3 - x2))` and `e53 := x5 - x3`:
- `B53_diff G := (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) - (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))`
  satisfies BOTH:
  1. `B53_diff G = - (N356 ⬝ᵥ (G.adjugate *ᵥ N235))` (for symmetric `G`, `Gᵀ = G`), and
  2. `B53_diff G = (e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp ⬝ᵥ (G *ᵥ (x3 - x2)))` (when `e53 ⬝ᵥ (G *ᵥ e53) ≠ 0`).
- By contrast, the `+` version `B53_plus G := (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) + (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))`
  from the `HT135` brief does NOT equal `± (N356 ⬝ᵥ (G.adjugate *ᵥ N235))` or
  `± (e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp ⬝ᵥ (G *ᵥ (x3 - x2)))` in general; we record an explicit
  counterexample (`G = 1`, `x2 = 0`, `x3 = e₀`, `x5 = 2•e₀`, `x6 = 2•e₀`, where `B53_plus = 2`
  while both RHS expressions vanish).
-/

namespace Minimality

open Matrix

section B53

/-- Depth of `x` along `c = x3 - x2` with respect to `G`. -/
def depth3 (G : Matrix (Fin 3) (Fin 3) ℝ) (x2 x3 x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ (x3 - x2))

/-- The signed `B53` expression with `-` (matching both `(ADJ FORM)` and `(GEOM)`). -/
def B53_diff (G : Matrix (Fin 3) (Fin 3) ℝ) (x2 x3 x5 x6 : Fin 3 → ℝ) : ℝ :=
  let e53 := x5 - x3
  let z3 := depth3 G x2 x3 x3
  let z5 := depth3 G x2 x3 x5
  let z6 := depth3 G x2 x3 x6
  (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) - (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))

/-- The `+` version literally written in the `HT135` prompt (counterexampled below). -/
def B53_plus (G : Matrix (Fin 3) (Fin 3) ℝ) (x2 x3 x5 x6 : Fin 3 → ℝ) : ℝ :=
  let e53 := x5 - x3
  let z3 := depth3 G x2 x3 x3
  let z5 := depth3 G x2 x3 x5
  let z6 := depth3 G x2 x3 x6
  (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) + (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))

/-- Normal vector `N356 = (x5 - x3) × (x6 - x3)`. -/
def N356 (x3 x5 x6 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Farkas3D.cross3 (x5 - x3) (x6 - x3)

/-- Normal vector `N235 = (x5 - x3) × (x2 - x3)`. -/
def N235 (x2 x3 x5 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Farkas3D.cross3 (x5 - x3) (x2 - x3)

/-- `G`-orthogonal projection of `x6 - x3` onto the `G`-complement of `e53 = x5 - x3`. -/
noncomputable def x6perp (G : Matrix (Fin 3) (Fin 3) ℝ) (x3 x5 x6 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let e53 := x5 - x3
  (x6 - x3) - (((x6 - x3) ⬝ᵥ (G *ᵥ e53)) / (e53 ⬝ᵥ (G *ᵥ e53))) • e53

private lemma dotProduct_fin3 (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mulVec_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-- **(ADJ FORM)**: For symmetric `G` (`Gᵀ = G`),
`B53_diff G x2 x3 x5 x6 = - (N356 x3 x5 x6 ⬝ᵥ (G.adjugate *ᵥ N235 x2 x3 x5))`. -/
theorem b53_diff_eq_neg_adj (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : Gᵀ = G)
    (x2 x3 x5 x6 : Fin 3 → ℝ) :
    B53_diff G x2 x3 x5 x6 = - (N356 x3 x5 x6 ⬝ᵥ (G.adjugate *ᵥ N235 x2 x3 x5)) := by
  have h10 : G 1 0 = G 0 1 := by simpa using congr_fun (congr_fun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congr_fun (congr_fun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congr_fun (congr_fun hG 1) 2
  simp only [B53_diff, depth3, N356, N235]
  simp only [dotProduct_fin3, mulVec_fin3, Matrix.adjugate_apply, Matrix.det_fin_three,
    Matrix.updateRow_apply,
    Farkas3D.cross3_apply_0, Farkas3D.cross3_apply_1, Farkas3D.cross3_apply_2,
    Pi.sub_apply]
  norm_num [Fin.ext_iff]
  rw [h10, h20, h21]
  ring

/-- **(GEOM)**: Provided `e53 ⬝ᵥ (G *ᵥ e53) ≠ 0`,
`B53_diff G x2 x3 x5 x6 = (e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp G x3 x5 x6 ⬝ᵥ (G *ᵥ (x3 - x2)))`. -/
theorem b53_diff_eq_geom (G : Matrix (Fin 3) (Fin 3) ℝ) (x2 x3 x5 x6 : Fin 3 → ℝ)
    (he : (x5 - x3) ⬝ᵥ (G *ᵥ (x5 - x3)) ≠ 0) :
    B53_diff G x2 x3 x5 x6 =
      ((x5 - x3) ⬝ᵥ (G *ᵥ (x5 - x3))) * (x6perp G x3 x5 x6 ⬝ᵥ (G *ᵥ (x3 - x2))) := by
  dsimp only [B53_diff, depth3, x6perp]
  rw [← sub_dotProduct x6 x3 (G *ᵥ (x3 - x2)), ← sub_dotProduct x5 x3 (G *ᵥ (x3 - x2))]
  rw [sub_dotProduct (x6 - x3) _ (G *ᵥ (x3 - x2)), smul_dotProduct, smul_eq_mul]
  field_simp [he]

/-- Helper: `G.PosDef` implies `Gᵀ = G` over `ℝ`. -/
lemma posDef_transpose_eq {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) : Gᵀ = G := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq

/-- Helper: `G.PosDef` and `v ≠ 0` imply `0 < v ⬝ᵥ (G *ᵥ v)`. -/
lemma posDef_dot_mulVec_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (G *ᵥ v) := by
  have h1 : (Finsupp.equivFunOnFinite.symm v : Fin 3 →₀ ℝ) ≠ 0 := by
    intro h
    apply hv
    rw [← Finsupp.equivFunOnFinite.apply_symm_apply v, h]
    rfl
  have hpos := hG.2 h1
  have hsum :
      ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
        (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * G i j * xj) =
        v ⬝ᵥ (G *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [star_trivial]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Finsupp.equivFunOnFinite.symm v) i * G i j * (Finsupp.equivFunOnFinite.symm v) j =
      v i * (G i j * v j)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    ring
  rw [hsum] at hpos
  exact hpos

/-- **Corollary 1 (Positive-definite orthogonality)**: If `G.PosDef`, `x5 ≠ x3`, and
`B53_diff G x2 x3 x5 x6 = 0`, then `x6perp G x3 x5 x6 ⬝ᵥ (G *ᵥ (x3 - x2)) = 0`. -/
theorem b53_diff_eq_zero_imp_x6perp_orth (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef)
    (x2 x3 x5 x6 : Fin 3 → ℝ) (hx : x5 ≠ x3)
    (hB : B53_diff G x2 x3 x5 x6 = 0) :
    x6perp G x3 x5 x6 ⬝ᵥ (G *ᵥ (x3 - x2)) = 0 := by
  have he_ne : (x5 - x3) ≠ 0 := sub_ne_zero.mpr hx
  have he_pos : 0 < (x5 - x3) ⬝ᵥ (G *ᵥ (x5 - x3)) := posDef_dot_mulVec_pos hG he_ne
  have hgeom := b53_diff_eq_geom G x2 x3 x5 x6 he_pos.ne'
  rw [hB] at hgeom
  exact (mul_eq_zero.mp hgeom.symm).resolve_left he_pos.ne'

/-- **Corollary 2a (Outer-product adjugate vanishing)**: If `G` is an outer product
`G i j = v i * w j`, then `G.adjugate = 0`. -/
theorem adjugate_eq_zero_of_outer (v w : Fin 3 → ℝ) :
    (Matrix.of (fun i j : Fin 3 => v i * w j)).adjugate = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
    ring

/-- **Corollary 2b (Rank-`≤ 1` adjugate vanishing)**: If `G.rank ≤ 1`, then
`G.adjugate = 0`, and consequently `N356 ⬝ᵥ (G.adjugate *ᵥ N235) = 0`. -/
theorem adjugate_eq_zero_of_rank_le_one (G : Matrix (Fin 3) (Fin 3) ℝ) (hr : G.rank ≤ 1) :
    G.adjugate = 0 := by
  have hfin : Module.finrank ℝ (LinearMap.range G.mulVecLin) ≤ 1 := by
    simpa [Matrix.rank] using hr
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfin
  have hcol : ∀ j : Fin 3, ∃ c : ℝ, G *ᵥ (Pi.single j 1) = c • (v : Fin 3 → ℝ) := fun j => by
    have hj : G *ᵥ (Pi.single j 1) ∈ LinearMap.range G.mulVecLin := ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := hv ⟨G *ᵥ (Pi.single j 1), hj⟩
    exact ⟨c, congr_arg Subtype.val hc.symm⟩
  choose w hw using hcol
  have hG : G = Matrix.of (fun i j => (v : Fin 3 → ℝ) i * w j) := by
    ext i j
    have hij := congr_fun (hw j) i
    simp only [mulVec_single, Pi.smul_apply, smul_eq_mul] at hij
    simpa [mul_comm] using hij
  rw [hG]
  exact adjugate_eq_zero_of_outer (v : Fin 3 → ℝ) w

theorem adj_form_eq_zero_of_rank_le_one (G : Matrix (Fin 3) (Fin 3) ℝ) (hr : G.rank ≤ 1)
    (x2 x3 x5 x6 : Fin 3 → ℝ) :
    N356 x3 x5 x6 ⬝ᵥ (G.adjugate *ᵥ N235 x2 x3 x5) = 0 := by
  rw [adjugate_eq_zero_of_rank_le_one G hr]
  simp

/-- **Counterexample to the `+` sign in `HT135`**:
For `G = 1`, `x2 = 0`, `x3 = e₀`, `x5 = 2 • e₀`, `x6 = 2 • e₀`,
`B53_plus = 2`, whereas `N356 ⬝ᵥ (G.adjugate *ᵥ N235) = 0` and
`(e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp ⬝ᵥ (G *ᵥ (x3 - x2))) = 0`. -/
theorem b53_plus_counterexample :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let x2 : Fin 3 → ℝ := 0
    let x3 : Fin 3 → ℝ := e0
    let x5 : Fin 3 → ℝ := (2 : ℝ) • e0
    let x6 : Fin 3 → ℝ := (2 : ℝ) • e0
    B53_plus G x2 x3 x5 x6 = 2 ∧
    N356 x3 x5 x6 ⬝ᵥ (G.adjugate *ᵥ N235 x2 x3 x5) = 0 ∧
    ((x5 - x3) ⬝ᵥ (G *ᵥ (x5 - x3))) * (x6perp G x3 x5 x6 ⬝ᵥ (G *ᵥ (x3 - x2))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [B53_plus, depth3]
    norm_num
  · simp [N356, N235, Farkas3D.cross3_apply_0, Farkas3D.cross3_apply_1, Farkas3D.cross3_apply_2,
      dotProduct_fin3]
  · simp [x6perp]
    norm_num

#print axioms b53_diff_eq_neg_adj
#print axioms b53_diff_eq_geom
#print axioms b53_diff_eq_zero_imp_x6perp_orth
#print axioms adjugate_eq_zero_of_outer
#print axioms adjugate_eq_zero_of_rank_le_one
#print axioms adj_form_eq_zero_of_rank_le_one
#print axioms b53_plus_counterexample

end B53

end Minimality
