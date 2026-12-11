module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Farkas3D: Universal 3D Cramer / Farkas Reduction (Theorem 3D-Farkas)

Formalizes Part (B) of Carbon A184 (`CARBON-RESPONSES.md`, `== A184 to Q184`):

1. **Exact 3D positive-dependence identity `(3D-ID)` (`cramer_3d_perp`, `cramer_3d_edges`):**
   For any `c` and `n_i, n_j, n_l ∈ c^⊥` (in particular `n_k := cross3 e_k c`),
   `det3 n_j n_l c • n_i + det3 n_l n_i c • n_j + det3 n_i n_j c • n_l = 0` in `Fin 3 → ℝ`.
2. **Universal explicit translation `(TAU-3D)` & `(ROW-3D)` (`tau3D`, `dotProduct_c_tau3D`,
   `dotProduct_ni_tau3D`, `dotProduct_nl_tau3D`, `dotProduct_nk_tau3D`, `row3D_eq`):**
   For `det3 n_i n_l c ≠ 0`, `tau3D c n_i n_l r_i r_l` satisfies `c ⬝ᵥ τ = 0`, `n_i ⬝ᵥ τ = r_i`,
   `n_l ⬝ᵥ τ = r_l`, and the exact linear-in-`G` row formula for any `n_k`.
3. **Exact 2-term, 1-term, and antiparallel Farkas functionals (`farkas_two_term`,
   `farkas_one_term`, `farkas_antiparallel`):**
   Exact collapse of `w_i A_i + w_j A_j + w_l A_l` to 2-term and 1-term forms, and of
   `A_i + λ A_j` for antiparallel pairs `n_i + λ • n_j = 0`.
4. **Feasibility (`feasible_implies_farkas`, `counterexample_converse_without_antiparallel`):**
   The forward implication (`∃ τ, ... → Φ > 0`) holds unconditionally for all positively
   spanning triples and antiparallel pairs. The converse requires BOTH positively spanning
   triples AND antiparallel pairs (a square/rectangle rim with `A = 0` has no positively
   spanning triples yet is infeasible); the full converse with antiparallel pairs + `n_k ≠ 0`
   is skipped here as it requires 2D Carathéodory + Farkas/Hahn-Banach separation in `c^⊥`.
-/

namespace Minimality.Farkas3D

open Matrix

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- 3D scalar triple product `a ⬝ᵥ (b × c)`. -/
def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a ⬝ᵥ cross3 b c

@[simp]
lemma cross3_apply_0 (a b : Fin 3 → ℝ) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp]
lemma cross3_apply_1 (a b : Fin 3 → ℝ) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp]
lemma cross3_apply_2 (a b : Fin 3 → ℝ) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma dotProduct_fin3 (a b : Fin 3 → ℝ) :
    a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma det3_eq (a b c : Fin 3 → ℝ) :
    det3 a b c =
      a 0 * (b 1 * c 2 - b 2 * c 1) +
      a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [det3, dotProduct_fin3]

lemma dotProduct_cross3_self_left (a b : Fin 3 → ℝ) : a ⬝ᵥ cross3 a b = 0 := by
  simp [dotProduct_fin3]; ring

lemma dotProduct_cross3_self_right (a b : Fin 3 → ℝ) : b ⬝ᵥ cross3 a b = 0 := by
  simp [dotProduct_fin3]; ring

lemma cross3_add_right (a b c : Fin 3 → ℝ) :
    cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext k; fin_cases k <;> simp <;> ring

lemma cross3_smul_right (r : ℝ) (a b : Fin 3 → ℝ) :
    cross3 a (r • b) = r • cross3 a b := by
  ext k; fin_cases k <;> simp <;> ring

lemma cross3_zero_right (a : Fin 3 → ℝ) : cross3 a 0 = 0 := by
  ext k; fin_cases k <;> simp

/-! ### 1. Exact 3D positive-dependence identity `(3D-ID)` -/

lemma lagrange_det3 (c n_i n_j n_l : Fin 3 → ℝ) :
    det3 n_j n_l c • n_i + det3 n_l n_i c • n_j + det3 n_i n_j c • n_l =
      det3 n_i n_j n_l • c := by
  ext k; fin_cases k <;> simp [det3_eq] <;> ring

/-- **Theorem 3D-Farkas Part 1 `(3D-ID)` (general `c^⊥` vectors):**
For any `c` and `n_i, n_j, n_l : Fin 3 → ℝ` orthogonal to `c`,
`det(n_j, n_l, c) • n_i + det(n_l, n_i, c) • n_j + det(n_i, n_j, c) • n_l = 0`. -/
theorem cramer_3d_perp (c n_i n_j n_l : Fin 3 → ℝ)
    (hi : c ⬝ᵥ n_i = 0) (hj : c ⬝ᵥ n_j = 0) (hl : c ⬝ᵥ n_l = 0) :
    det3 n_j n_l c • n_i + det3 n_l n_i c • n_j + det3 n_i n_j c • n_l = 0 := by
  rw [lagrange_det3]
  by_cases hc : c = 0
  · simp [hc]
  · have hcc : 0 < c ⬝ᵥ c := by
      rw [dotProduct_fin3]
      have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hc
        ext k; fin_cases k <;> simp [h]
      rcases hne with h0 | h1 | h2
      · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (c 1), mul_self_nonneg (c 2)]
      · nlinarith [mul_self_nonneg (c 0), mul_self_pos.mpr h1, mul_self_nonneg (c 2)]
      · nlinarith [mul_self_nonneg (c 0), mul_self_nonneg (c 1), mul_self_pos.mpr h2]
    have hzero : c ⬝ᵥ (det3 n_i n_j n_l • c) = 0 := by
      rw [← lagrange_det3]
      simp [dotProduct_add, dotProduct_smul, hi, hj, hl]
    rw [dotProduct_smul, smul_eq_mul] at hzero
    have hdet : det3 n_i n_j n_l = 0 := (mul_eq_zero.mp hzero).resolve_right hcc.ne'
    simp [hdet]

/-- **Theorem 3D-Farkas Part 1 `(3D-ID)` (edge-normal form):**
For `n_k := cross3 e_k c`, orthogonality `c ⬝ᵥ n_k = 0` is automatic. -/
theorem cramer_3d_edges (c e_i e_j e_l : Fin 3 → ℝ) :
    let n_i := cross3 e_i c
    let n_j := cross3 e_j c
    let n_l := cross3 e_l c
    det3 n_j n_l c • n_i + det3 n_l n_i c • n_j + det3 n_i n_j c • n_l = 0 :=
  cramer_3d_perp c (cross3 e_i c) (cross3 e_j c) (cross3 e_l c)
    (dotProduct_cross3_self_right e_i c)
    (dotProduct_cross3_self_right e_j c)
    (dotProduct_cross3_self_right e_l c)

/-! ### 2. Universal explicit translation `(TAU-3D)` and `(ROW-3D)` -/

/-- Universal 3D Cramer translation `(TAU-3D)`:
`τ := (1 / det(n_i, n_l, c)) * (r_i * (n_l × c) - r_l * (n_i × c))`. -/
noncomputable def tau3D (c n_i n_l : Fin 3 → ℝ) (r_i r_l : ℝ) : Fin 3 → ℝ :=
  (det3 n_i n_l c)⁻¹ • (r_i • cross3 n_l c - r_l • cross3 n_i c)

/-- `c ⬝ᵥ tau3D = 0` identically (zero "mod c" ambiguity). -/
theorem dotProduct_c_tau3D (c n_i n_l : Fin 3 → ℝ) (r_i r_l : ℝ) :
    c ⬝ᵥ tau3D c n_i n_l r_i r_l = 0 := by
  simp only [tau3D, dotProduct_fin3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

/-- `n_i ⬝ᵥ tau3D = r_i` whenever `det3 n_i n_l c ≠ 0`. -/
theorem dotProduct_ni_tau3D {c n_i n_l : Fin 3 → ℝ} (hD : det3 n_i n_l c ≠ 0)
    (r_i r_l : ℝ) :
    n_i ⬝ᵥ tau3D c n_i n_l r_i r_l = r_i := by
  simp only [tau3D, dotProduct_fin3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  field_simp [hD]
  simp only [det3_eq]
  ring

/-- `n_l ⬝ᵥ tau3D = r_l` whenever `det3 n_i n_l c ≠ 0`. -/
theorem dotProduct_nl_tau3D {c n_i n_l : Fin 3 → ℝ} (hD : det3 n_i n_l c ≠ 0)
    (r_i r_l : ℝ) :
    n_l ⬝ᵥ tau3D c n_i n_l r_i r_l = r_l := by
  have hD' : det3 n_i n_l c ≠ 0 := hD
  simp only [tau3D, dotProduct_fin3, det3_eq] at hD' ⊢
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross3_apply_0, cross3_apply_1,
    cross3_apply_2]
  field_simp [hD']
  ring

/-- General `(ROW-3D)` pairing: for any `n_k`,
`n_k ⬝ᵥ tau3D = (det3 n_k n_l c * r_i + det3 n_i n_k c * r_l) / det3 n_i n_l c`. -/
theorem dotProduct_nk_tau3D {c n_i n_l : Fin 3 → ℝ} (hD : det3 n_i n_l c ≠ 0)
    (n_k : Fin 3 → ℝ) (r_i r_l : ℝ) :
    n_k ⬝ᵥ tau3D c n_i n_l r_i r_l =
      (det3 n_k n_l c * r_i + det3 n_i n_k c * r_l) / det3 n_i n_l c := by
  have hD' : det3 n_i n_l c ≠ 0 := hD
  simp only [tau3D, dotProduct_fin3, det3_eq] at hD' ⊢
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross3_apply_0, cross3_apply_1,
    cross3_apply_2]
  field_simp [hD']
  ring

/-- Rotational right-hand side `A(σ, G, x_p, n) := -(σ × n) ⬝ᵥ (G *ᵥ x_p)`. -/
def rotRHS (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_p n : Fin 3 → ℝ) : ℝ :=
  -(cross3 σ n) ⬝ᵥ (G *ᵥ x_p)

/-- Linearized motion row `R(p, e; G) := (σ × n) ⬝ᵥ (G *ᵥ x_p) + n ⬝ᵥ τ = n ⬝ᵥ τ - rotRHS`. -/
def row3D (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_p n τ : Fin 3 → ℝ) : ℝ :=
  (cross3 σ n) ⬝ᵥ (G *ᵥ x_p) + n ⬝ᵥ τ

lemma row3D_eq_sub_rotRHS (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (x_p n τ : Fin 3 → ℝ) :
    row3D σ G x_p n τ = n ⬝ᵥ τ - rotRHS σ G x_p n := by
  simp [row3D, rotRHS]; ring

/-- `(ROW-3D)` for `row3D` at `tau3D`. -/
theorem row3D_tau3D {c n_i n_l : Fin 3 → ℝ} (hD : det3 n_i n_l c ≠ 0)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_p n_k : Fin 3 → ℝ) (r_i r_l : ℝ) :
    row3D σ G x_p n_k (tau3D c n_i n_l r_i r_l) =
      (cross3 σ n_k) ⬝ᵥ (G *ᵥ x_p) +
        (det3 n_k n_l c * r_i + det3 n_i n_k c * r_l) / det3 n_i n_l c := by
  rw [row3D, dotProduct_nk_tau3D hD]

/-! ### 3. Exact 2-term, 1-term, and antiparallel Farkas functionals -/

/-- **Theorem 3D-Farkas Part 2 `(2-TERM)`:**
For any `n_i, n_j, n_l ∈ c^⊥` with `w_i := det3 n_j n_l c`, `w_j := det3 n_l n_i c`,
`w_l := det3 n_i n_j c`,
`w_i A_i + w_j A_j + w_l A_l = -w_i (σ × n_i) ⬝ᵥ (G *ᵥ (x_{p_i} - x_{p_l}))
                               -w_j (σ × n_j) ⬝ᵥ (G *ᵥ (x_{p_j} - x_{p_l}))`. -/
theorem farkas_two_term (c n_i n_j n_l : Fin 3 → ℝ)
    (hi : c ⬝ᵥ n_i = 0) (hj : c ⬝ᵥ n_j = 0) (hl : c ⬝ᵥ n_l = 0)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_pi x_pj x_pl : Fin 3 → ℝ) :
    let w_i := det3 n_j n_l c
    let w_j := det3 n_l n_i c
    let w_l := det3 n_i n_j c
    w_i * rotRHS σ G x_pi n_i + w_j * rotRHS σ G x_pj n_j + w_l * rotRHS σ G x_pl n_l =
      -w_i * ((cross3 σ n_i) ⬝ᵥ (G *ᵥ (x_pi - x_pl))) -
       w_j * ((cross3 σ n_j) ⬝ᵥ (G *ᵥ (x_pj - x_pl))) := by
  intro w_i w_j w_l
  have hcr := cramer_3d_perp c n_i n_j n_l hi hj hl
  have hcross : w_i • cross3 σ n_i + w_j • cross3 σ n_j + w_l • cross3 σ n_l = 0 := by
    calc w_i • cross3 σ n_i + w_j • cross3 σ n_j + w_l • cross3 σ n_l
        = cross3 σ (w_i • n_i + w_j • n_j + w_l • n_l) := by
          simp only [cross3_add_right, cross3_smul_right]
      _ = cross3 σ 0 := by rw [hcr]
      _ = 0 := cross3_zero_right σ
  have hdot : (w_i • cross3 σ n_i + w_j • cross3 σ n_j + w_l • cross3 σ n_l) ⬝ᵥ
      (G *ᵥ x_pl) = 0 := by
    rw [hcross, zero_dotProduct]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
  simp only [rotRHS, Matrix.mulVec_sub, dotProduct_sub, neg_dotProduct]
  linarith

/-- **Theorem 3D-Farkas Part 2 `(1-TERM)`:**
When edges `j` and `l` meet at a common vertex `x_v` (`x_{p_j} = x_{p_l} = x_v`),
`w_i A_i + w_j A_j + w_l A_l = w_i * ((σ × n_i) ⬝ᵥ (G *ᵥ (x_v - x_{p_i})))`. -/
theorem farkas_one_term (c n_i n_j n_l : Fin 3 → ℝ)
    (hi : c ⬝ᵥ n_i = 0) (hj : c ⬝ᵥ n_j = 0) (hl : c ⬝ᵥ n_l = 0)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_pi x_v : Fin 3 → ℝ) :
    let w_i := det3 n_j n_l c
    let w_j := det3 n_l n_i c
    let w_l := det3 n_i n_j c
    w_i * rotRHS σ G x_pi n_i + w_j * rotRHS σ G x_v n_j + w_l * rotRHS σ G x_v n_l =
      w_i * ((cross3 σ n_i) ⬝ᵥ (G *ᵥ (x_v - x_pi))) := by
  intro w_i w_j w_l
  rw [farkas_two_term c n_i n_j n_l hi hj hl σ G x_pi x_v x_v]
  have hneg : x_v - x_pi = -(x_pi - x_v) := by abel
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, hneg,
    Matrix.mulVec_neg, dotProduct_neg]
  ring

/-- **Theorem 3D-Farkas Part 2 (antiparallel pair):**
When `n_i + lam • n_j = 0`,
`rotRHS σ G x_{p_i} n_i + lam * rotRHS σ G x_{p_j} n_j = (σ × n_i) ⬝ᵥ (G *ᵥ (x_{p_j} - x_{p_i}))`. -/
theorem farkas_antiparallel (n_i n_j : Fin 3 → ℝ) (lam : ℝ) (hanti : n_i + lam • n_j = 0)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_pi x_pj : Fin 3 → ℝ) :
    rotRHS σ G x_pi n_i + lam * rotRHS σ G x_pj n_j =
      (cross3 σ n_i) ⬝ᵥ (G *ᵥ (x_pj - x_pi)) := by
  have hcross : cross3 σ n_i + lam • cross3 σ n_j = 0 := by
    calc cross3 σ n_i + lam • cross3 σ n_j
        = cross3 σ (n_i + lam • n_j) := by simp only [cross3_add_right, cross3_smul_right]
      _ = cross3 σ 0 := by rw [hanti]
      _ = 0 := cross3_zero_right σ
  have hdot : (cross3 σ n_i + lam • cross3 σ n_j) ⬝ᵥ (G *ᵥ x_pj) = 0 := by
    rw [hcross, zero_dotProduct]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
  simp only [rotRHS, Matrix.mulVec_sub, dotProduct_sub, neg_dotProduct]
  linarith

/-! ### 4. Feasibility (forward direction & counterexample without antiparallel pairs) -/

/-- Forward feasibility: if some `τ` satisfies all rows `row3D σ G (x_p k) (n k) τ < 0`,
then every positively spanning triple has `0 < w_i A_i + w_j A_j + w_l A_l`, and every
antiparallel pair `n_i + λ • n_j = 0` (`0 < λ`) has `0 < A_i + λ A_j`. -/
theorem feasible_implies_farkas {m : ℕ} (n x_p : Fin m → Fin 3 → ℝ)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hfeas : ∃ τ : Fin 3 → ℝ, ∀ k : Fin m, row3D σ G (x_p k) (n k) τ < 0) :
    (∀ i j l : Fin m, ∀ w_i w_j w_l : ℝ,
      0 < w_i → 0 < w_j → 0 < w_l →
      w_i • n i + w_j • n j + w_l • n l = 0 →
      0 < w_i * rotRHS σ G (x_p i) (n i) +
          w_j * rotRHS σ G (x_p j) (n j) +
          w_l * rotRHS σ G (x_p l) (n l)) ∧
    (∀ i j : Fin m, ∀ lam : ℝ,
      0 < lam → n i + lam • n j = 0 →
      0 < rotRHS σ G (x_p i) (n i) + lam * rotRHS σ G (x_p j) (n j)) := by
  rcases hfeas with ⟨τ, hτ⟩
  refine ⟨?_, ?_⟩
  · intro i j l w_i w_j w_l hwi hwj hwl hdep
    have hi := hτ i
    have hj := hτ j
    have hl := hτ l
    rw [row3D_eq_sub_rotRHS] at hi hj hl
    have hdot : (w_i • n i + w_j • n j + w_l • n l) ⬝ᵥ τ = 0 := by
      rw [hdep, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
    nlinarith
  · intro i j lam hlam hanti
    have hi := hτ i
    have hj := hτ j
    rw [row3D_eq_sub_rotRHS] at hi hj
    have hdot : (n i + lam • n j) ⬝ᵥ τ = 0 := by
      rw [hanti, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
    nlinarith

/-- Counterexample to the converse if antiparallel pairs are omitted:
On a 4-gon rim with `c = ![0, 0, 1]` and `n = ![ ![1,0,0], ![0,1,0], ![-1,0,0], ![0,-1,0] ]`
and `A = 0`, there are NO triples `(i, j, l)` with `det3 (n j) (n l) c > 0`,
`det3 (n l) (n i) c > 0`, `det3 (n i) (n j) c > 0`, so the triple condition holds vacuously,
yet no `τ` satisfies `n k ⬝ᵥ τ < 0` for all `k`. -/
theorem counterexample_converse_without_antiparallel :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    let n : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]
    (∀ i j l : Fin 4,
      ¬ (0 < det3 (n j) (n l) c ∧ 0 < det3 (n l) (n i) c ∧ 0 < det3 (n i) (n j) c)) ∧
    ¬ ∃ τ : Fin 3 → ℝ, ∀ k : Fin 4, n k ⬝ᵥ τ < 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [det3_eq]
  · rintro ⟨τ, hτ⟩
    have h0 := hτ 0
    have h2 := hτ 2
    simp only [dotProduct_fin3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, zero_mul, add_zero, neg_mul] at h0 h2
    linarith

/-! ### 5. Satisfiability examples -/

/-- Satisfiability example 1: Non-degenerate 3D view `c = ![1, 1, 1]`, three rim edges
`e0, e1, e2` whose normals `n_k := cross3 e_k c` positively span `c^⊥`, and a non-diagonal `G`. -/
example :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    let e1 : Fin 3 → ℝ := ![0, 1, 0]
    let e2 : Fin 3 → ℝ := ![-1, -1, 0]
    let n0 := cross3 e0 c
    let n1 := cross3 e1 c
    let n2 := cross3 e2 c
    let w0 := det3 n1 n2 c
    let w1 := det3 n2 n0 c
    let w2 := det3 n0 n1 c
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1/10, 0; 1/10, 1, 1/10; 0, 1/10, 1]
    let σ : Fin 3 → ℝ := ![-1, 0, 0]
    let x0 : Fin 3 → ℝ := ![0, 0, 0]
    let x1 : Fin 3 → ℝ := ![1, 0, 0]
    let x2 : Fin 3 → ℝ := ![0, 1, 0]
    0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧
      det3 n0 n2 c ≠ 0 ∧
      c ⬝ᵥ tau3D c n0 n2 2 3 = 0 ∧
      n0 ⬝ᵥ tau3D c n0 n2 2 3 = 2 ∧
      n2 ⬝ᵥ tau3D c n0 n2 2 3 = 3 ∧
      0 < w0 * rotRHS σ G x0 n0 + w1 * rotRHS σ G x1 n1 + w2 * rotRHS σ G x2 n2 := by
  dsimp only
  have hc0 : det3 (cross3 ![1, 0, 0] ![1, 1, 1]) (cross3 ![-1, -1, 0] ![1, 1, 1]) ![1, 1, 1] ≠ 0 := by
    simp [det3_eq]; norm_num
  refine ⟨?_, ?_, ?_, hc0,
    dotProduct_c_tau3D _ _ _ 2 3,
    dotProduct_ni_tau3D hc0 2 3,
    dotProduct_nl_tau3D hc0 2 3, ?_⟩
  · simp [det3_eq]; norm_num
  · simp [det3_eq]; norm_num
  · simp [det3_eq]; norm_num
  · simp [rotRHS, det3_eq, dotProduct_fin3]; norm_num

/-- Satisfiability example 2: Antiparallel pair `n0 + (1/2) • n1 = 0`. -/
example :
    let n0 : Fin 3 → ℝ := ![1, 0, 0]
    let n1 : Fin 3 → ℝ := ![-2, 0, 0]
    let σ : Fin 3 → ℝ := ![0, 1, 0]
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x0 : Fin 3 → ℝ := ![0, 0, 0]
    let x1 : Fin 3 → ℝ := ![0, 0, 1]
    n0 + (1/2 : ℝ) • n1 = 0 ∧
      rotRHS σ G x0 n0 + (1/2 : ℝ) * rotRHS σ G x1 n1 = -1 := by
  dsimp only
  have hanti : (![1, 0, 0] : Fin 3 → ℝ) + (1/2 : ℝ) • ![-2, 0, 0] = 0 := by
    ext k; fin_cases k <;> norm_num
  refine ⟨hanti, ?_⟩
  rw [farkas_antiparallel _ _ _ hanti]
  simp [cross3]

end Minimality.Farkas3D

#print axioms Minimality.Farkas3D.cramer_3d_perp
#print axioms Minimality.Farkas3D.cramer_3d_edges
#print axioms Minimality.Farkas3D.dotProduct_c_tau3D
#print axioms Minimality.Farkas3D.dotProduct_ni_tau3D
#print axioms Minimality.Farkas3D.dotProduct_nl_tau3D
#print axioms Minimality.Farkas3D.dotProduct_nk_tau3D
#print axioms Minimality.Farkas3D.row3D_tau3D
#print axioms Minimality.Farkas3D.farkas_two_term
#print axioms Minimality.Farkas3D.farkas_one_term
#print axioms Minimality.Farkas3D.farkas_antiparallel
#print axioms Minimality.Farkas3D.feasible_implies_farkas
#print axioms Minimality.Farkas3D.counterexample_converse_without_antiparallel
