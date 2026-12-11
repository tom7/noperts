module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
public import Minimality.Farkas3D

@[expose] public section

/-!
# PlaneNormalSpin: Lemma PN, Torque-Vector Structure, and Cofactor Identity `(ADJ-V)`

Formalizes:
1. **Lemma PN (`sigmaL`, `sigmaL_dot_w1`, `sigmaL_dot_w2`, `sigmaL_dot_w3`, `sigmaL_dot_comb`,
   `sigmaL_dot_general`, `sigmaL_pos_family`):**
   For `w1, w2, w3 : Fin 3 → ℝ`, `σ_L := w1 × w2 + w2 × w3 + w3 × w1` satisfies
   `σ_L ⬝ᵥ wi = det3 w1 w2 w3`, `σ_L ⬝ᵥ (c1 • w1 + c2 • w2 + c3 • w3) = det3 w1 w2 w3 * (c1 + c2 + c3)`,
   and `σ_L ⬝ᵥ wT = det3 wT w2 w3 + det3 w1 wT w3 + det3 w1 w2 wT`, with the positivity
   corollary for finite nonnegative nonzero families when `0 < det3 w1 w2 w3`.
2. **Torque-Vector Structure (`symm_cross_cross`, `torqueVec_decomp`, `det3_torqueVec_four_term`):**
   For symmetric `G`, `(G *ᵥ y) × (c × d) = (y ⬝ᵥ (G *ᵥ d)) • c - (y ⬝ᵥ (G *ᵥ c)) • d`;
   for `w_T := ∑ i, lam i • ((G *ᵥ y i) × (c × d i))`, `w_T = α_T • c - δ_T`, giving the exact
   four-term determinant expansion `det3 w1 w2 w3`.
3. **Cofactor Identity `(ADJ-V)` (`adj_v_steps`, `adj_v_sign_counterexample`):**
   For symmetric `G`, `((G *ᵥ v) × n) ⬝ᵥ (G *ᵥ d) = det3 (G *ᵥ v) n (G *ᵥ d) =
   -(n ⬝ᵥ (G.adjugate *ᵥ (v × d))) = -(v ⬝ᵥ (d × (G.adjugate *ᵥ n))) = v ⬝ᵥ ((G.adjugate *ᵥ n) × d)`.
   Note: Carbon A188's final step `v ⬝ᵥ (d × ((adj G) n))` has the opposite sign (verified by
   counterexample at `G = 1, v = ![1,0,0], n = ![0,1,0], d = ![0,0,1]`: LHS = `1`, Carbon RHS = `-1`).
-/

namespace Minimality.PlaneNormalSpin

open Matrix
open Minimality.Farkas3D

/-! ### 1. Lemma PN (Plane-Normal Spin) -/

/-- Plane-normal spin `σ_L := w₁ × w₂ + w₂ × w₃ + w₃ × w₁`. -/
def sigmaL (w1 w2 w3 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 w1 w2 + cross3 w2 w3 + cross3 w3 w1

lemma det3_cyc1 (a b c : Fin 3 → ℝ) : det3 a b c = det3 b c a := by
  simp only [det3_eq]; ring

lemma det3_cyc2 (a b c : Fin 3 → ℝ) : det3 a b c = det3 c a b := by
  simp only [det3_eq]; ring

theorem sigmaL_dot_w1 (w1 w2 w3 : Fin 3 → ℝ) :
    sigmaL w1 w2 w3 ⬝ᵥ w1 = det3 w1 w2 w3 := by
  simp only [sigmaL, det3_eq, dotProduct_fin3, Pi.add_apply,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem sigmaL_dot_w2 (w1 w2 w3 : Fin 3 → ℝ) :
    sigmaL w1 w2 w3 ⬝ᵥ w2 = det3 w1 w2 w3 := by
  simp only [sigmaL, det3_eq, dotProduct_fin3, Pi.add_apply,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem sigmaL_dot_w3 (w1 w2 w3 : Fin 3 → ℝ) :
    sigmaL w1 w2 w3 ⬝ᵥ w3 = det3 w1 w2 w3 := by
  simp only [sigmaL, det3_eq, dotProduct_fin3, Pi.add_apply,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem sigmaL_dot_comb (w1 w2 w3 : Fin 3 → ℝ) (c1 c2 c3 : ℝ) :
    sigmaL w1 w2 w3 ⬝ᵥ (c1 • w1 + c2 • w2 + c3 • w3) =
      det3 w1 w2 w3 * (c1 + c2 + c3) := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    sigmaL_dot_w1, sigmaL_dot_w2, sigmaL_dot_w3]
  ring

theorem sigmaL_dot_general (w1 w2 w3 wT : Fin 3 → ℝ) :
    sigmaL w1 w2 w3 ⬝ᵥ wT =
      det3 wT w2 w3 + det3 w1 wT w3 + det3 w1 w2 wT := by
  simp only [sigmaL, det3_eq, dotProduct_fin3, Pi.add_apply,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

/-- Corollary: if `0 < det3 w1 w2 w3` and every `wT` in a finite family is a nonnegative
nonzero combination of `w1, w2, w3`, then `0 < sigmaL w1 w2 w3 ⬝ᵥ wT` for all `T`. -/
theorem sigmaL_pos_family {m : ℕ} (w1 w2 w3 : Fin 3 → ℝ) (hdet : 0 < det3 w1 w2 w3)
    (c1 c2 c3 : Fin m → ℝ)
    (hc1 : ∀ t, 0 ≤ c1 t) (hc2 : ∀ t, 0 ≤ c2 t) (hc3 : ∀ t, 0 ≤ c3 t)
    (hnz : ∀ t, c1 t ≠ 0 ∨ c2 t ≠ 0 ∨ c3 t ≠ 0) :
    ∀ t : Fin m, 0 < sigmaL w1 w2 w3 ⬝ᵥ (c1 t • w1 + c2 t • w2 + c3 t • w3) := by
  intro t
  rw [sigmaL_dot_comb]
  have hsum : 0 < c1 t + c2 t + c3 t := by
    have h1 := hc1 t
    have h2 := hc2 t
    have h3 := hc3 t
    rcases hnz t with h | h | h
    · have : 0 < c1 t := lt_of_le_of_ne h1 h.symm; linarith
    · have : 0 < c2 t := lt_of_le_of_ne h2 h.symm; linarith
    · have : 0 < c3 t := lt_of_le_of_ne h3 h.symm; linarith
  exact mul_pos hdet hsum

/-! ### 2. Torque-vector structure and four-term determinant formula -/

/-- For symmetric `G`, `(G *ᵥ y) × (c × d) = (y ⬝ᵥ (G *ᵥ d)) • c - (y ⬝ᵥ (G *ᵥ c)) • d`. -/
theorem symm_cross_cross {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (y c d : Fin 3 → ℝ) :
    cross3 (G *ᵥ y) (cross3 c d) =
      (y ⬝ᵥ (G *ᵥ d)) • c - (y ⬝ᵥ (G *ᵥ c)) • d := by
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h10, h20, h21] <;>
    ring

/-- Torque vector of a circuit: `w_T := ∑ i, lam i • ((G *ᵥ y i) × (c × d i))`. -/
def torqueVec {k : ℕ} (G : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ i : Fin k, lam i • cross3 (G *ᵥ y i) (cross3 c (d i))

def alphaT {k : ℕ} (G : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin k, lam i * (y i ⬝ᵥ (G *ᵥ d i))

def deltaT {k : ℕ} (G : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ i : Fin k, (lam i * (y i ⬝ᵥ (G *ᵥ c))) • d i

/-- Decomposition `w_T = α_T • c - δ_T` for symmetric `G`. -/
theorem torqueVec_decomp {k : ℕ} {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (c : Fin 3 → ℝ) (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) :
    torqueVec G c lam y d =
      alphaT G lam y d • c - deltaT G c lam y d := by
  simp only [torqueVec, alphaT, deltaT]
  have hterm : ∀ i : Fin k,
      lam i • cross3 (G *ᵥ y i) (cross3 c (d i)) =
        (lam i * (y i ⬝ᵥ (G *ᵥ d i))) • c - (lam i * (y i ⬝ᵥ (G *ᵥ c))) • d i := by
    intro i
    rw [symm_cross_cross hG, smul_sub, smul_smul, smul_smul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]

/-- Four-term determinant formula for `w_i = α_i • c - δ_i`. -/
theorem det3_torqueVec_four_term (c delta1 delta2 delta3 : Fin 3 → ℝ)
    (alpha1 alpha2 alpha3 : ℝ) :
    det3 (alpha1 • c - delta1) (alpha2 • c - delta2) (alpha3 • c - delta3) =
      alpha1 * det3 c delta2 delta3 +
      alpha2 * det3 delta1 c delta3 +
      alpha3 * det3 delta1 delta2 c -
      det3 delta1 delta2 delta3 := by
  simp only [det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 3. Cofactor identity `(ADJ-V)` (Carbon A188 Part A item 1) -/

/-- For symmetric `G` (`Gᵀ = G`), `(G *ᵥ a) × (G *ᵥ b) = G.adjugate *ᵥ (a × b)`. -/
theorem cross3_mulVec_eq_adjugate {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (a b : Fin 3 → ℝ) :
    cross3 (G *ᵥ a) (G *ᵥ b) = G.adjugate *ᵥ cross3 a b := by
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  ext k; fin_cases k <;>
    simp only [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.adjugate_apply, Matrix.det_fin_three,
      Matrix.updateRow_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, h10, h20, h21] <;>
    norm_num <;>
    ring

/-- **`(ADJ-V)` with all intermediate steps (corrected sign on the final step):**
For symmetric `G`:
`((G *ᵥ v) × n) ⬝ᵥ (G *ᵥ d) = det3 (G *ᵥ v) n (G *ᵥ d) = -(n ⬝ᵥ (G.adjugate *ᵥ (v × d)))`
`= -(v ⬝ᵥ (d × (G.adjugate *ᵥ n))) = v ⬝ᵥ ((G.adjugate *ᵥ n) × d)`. -/
theorem adj_v_steps {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (v n d : Fin 3 → ℝ) :
    cross3 (G *ᵥ v) n ⬝ᵥ (G *ᵥ d) = det3 (G *ᵥ v) n (G *ᵥ d) ∧
    det3 (G *ᵥ v) n (G *ᵥ d) = -(n ⬝ᵥ (G.adjugate *ᵥ cross3 v d)) ∧
    -(n ⬝ᵥ (G.adjugate *ᵥ cross3 v d)) = -(v ⬝ᵥ cross3 d (G.adjugate *ᵥ n)) ∧
    -(v ⬝ᵥ cross3 d (G.adjugate *ᵥ n)) = v ⬝ᵥ cross3 (G.adjugate *ᵥ n) d := by
  have h1 : cross3 (G *ᵥ v) n ⬝ᵥ (G *ᵥ d) = det3 (G *ᵥ v) n (G *ᵥ d) := by
    simp only [det3_eq, cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h2 : det3 (G *ᵥ v) n (G *ᵥ d) = -(n ⬝ᵥ (G.adjugate *ᵥ cross3 v d)) := by
    rw [← cross3_mulVec_eq_adjugate hG v d]
    simp only [det3_eq, cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hadj : G.adjugateᵀ = G.adjugate := by
    rw [Matrix.adjugate_transpose, hG]
  have h10 : G.adjugate 1 0 = G.adjugate 0 1 := by
    simpa using congrFun (congrFun hadj 0) 1
  have h20 : G.adjugate 2 0 = G.adjugate 0 2 := by
    simpa using congrFun (congrFun hadj 0) 2
  have h21 : G.adjugate 2 1 = G.adjugate 1 2 := by
    simpa using congrFun (congrFun hadj 1) 2
  have h3 : -(n ⬝ᵥ (G.adjugate *ᵥ cross3 v d)) = -(v ⬝ᵥ cross3 d (G.adjugate *ᵥ n)) := by
    simp only [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10, h20, h21]
    ring
  have h4 : -(v ⬝ᵥ cross3 d (G.adjugate *ᵥ n)) = v ⬝ᵥ cross3 (G.adjugate *ᵥ n) d := by
    simp only [cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨h1, h2, h3, h4⟩

/-- Counterexample showing Carbon A188's final expression `v ⬝ᵥ (d × (adj G *ᵥ n))`
has the opposite sign: at `G = 1, v = ![1,0,0], n = ![0,1,0], d = ![0,0,1]`,
`((G *ᵥ v) × n) ⬝ᵥ (G *ᵥ d) = 1 ≠ -1 = v ⬝ᵥ (d × (G.adjugate *ᵥ n))`. -/
theorem adj_v_sign_counterexample :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let v : Fin 3 → ℝ := ![1, 0, 0]
    let n : Fin 3 → ℝ := ![0, 1, 0]
    let d : Fin 3 → ℝ := ![0, 0, 1]
    cross3 (G *ᵥ v) n ⬝ᵥ (G *ᵥ d) = 1 ∧
      v ⬝ᵥ cross3 d (G.adjugate *ᵥ n) = -1 := by
  dsimp only
  simp [cross3, Matrix.adjugate_one]

/-! ### 4. Rational satisfiability examples -/

/-- Satisfiability example 1: Lemma PN on a positive-determinant triple `(w1, w2, w3)`. -/
example :
    let w1 : Fin 3 → ℝ := ![1, 0, 0]
    let w2 : Fin 3 → ℝ := ![0, 1, 0]
    let w3 : Fin 3 → ℝ := ![0, 0, 1]
    0 < det3 w1 w2 w3 ∧
      sigmaL w1 w2 w3 = ![1, 1, 1] ∧
      0 < sigmaL w1 w2 w3 ⬝ᵥ ((2 : ℝ) • w1 + (3 : ℝ) • w2 + (1/2 : ℝ) • w3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [det3_eq]
  · ext k; fin_cases k <;> simp [sigmaL, cross3]
  · rw [sigmaL_dot_comb]; simp [det3_eq]; norm_num

/-- Satisfiability example 2: `(ADJ-V)` on a non-diagonal symmetric `G`. -/
example :
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1/2, 0; -1/2, 3, -1/4; 0, -1/4, 4]
    let v : Fin 3 → ℝ := ![1, 2, -1]
    let n : Fin 3 → ℝ := ![0, 1, 3]
    let d : Fin 3 → ℝ := ![2, -1, 1]
    cross3 (G *ᵥ v) n ⬝ᵥ (G *ᵥ d) = v ⬝ᵥ cross3 (G.adjugate *ᵥ n) d := by
  dsimp only
  have hG : (!![(2 : ℝ), -1/2, 0; -1/2, 3, -1/4; 0, -1/4, 4] :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      !![2, -1/2, 0; -1/2, 3, -1/4; 0, -1/4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have h := adj_v_steps hG ![1, 2, -1] ![0, 1, 3] ![2, -1, 1]
  linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

end Minimality.PlaneNormalSpin

#print axioms Minimality.PlaneNormalSpin.sigmaL_dot_w1
#print axioms Minimality.PlaneNormalSpin.sigmaL_dot_w2
#print axioms Minimality.PlaneNormalSpin.sigmaL_dot_w3
#print axioms Minimality.PlaneNormalSpin.sigmaL_dot_comb
#print axioms Minimality.PlaneNormalSpin.sigmaL_dot_general
#print axioms Minimality.PlaneNormalSpin.sigmaL_pos_family
#print axioms Minimality.PlaneNormalSpin.symm_cross_cross
#print axioms Minimality.PlaneNormalSpin.torqueVec_decomp
#print axioms Minimality.PlaneNormalSpin.det3_torqueVec_four_term
#print axioms Minimality.PlaneNormalSpin.cross3_mulVec_eq_adjugate
#print axioms Minimality.PlaneNormalSpin.adj_v_steps
#print axioms Minimality.PlaneNormalSpin.adj_v_sign_counterexample
