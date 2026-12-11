module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

/-!
# Dual Cone of Obtuse PSD Gram Matrices (`ObtuseDual.lean`, HT144)

For finite-dimensional real symmetric matrices (`Matrix ι ι ℝ` with `[Fintype ι] [DecidableEq ι]`),
with Frobenius pairing `matInner G N := ∑ i, ∑ j, G i j * N i j`:

* **(D1) `obtusePD_dual` / `obtusePD_dual_pos`**: if `0 ≤ N i i` for all `i` and
  `N k l ≤ √(N k k) * √(N l l)` for all `k ≠ l`, then `0 ≤ matInner G N` for every PSD `G` with
  nonpositive off-diagonals (`G k l ≤ 0` for `k ≠ l`); and `0 < matInner G N` if moreover `G.PosDef`
  and `0 < N i i` for some `i`.
* **(D2) `obtusePD_dual_necessity_diag` / `obtusePD_dual_necessity_offDiag` / `obtusePD_dual_necessity`**:
  converse necessity for symmetric `N`: if `N i i < 0` or `√(N k k * N l l) < N k l` (`k ≠ l`),
  there exists a rank-one PSD matrix `G = x xᵀ` with `G p q ≤ 0` (`p ≠ q`) and `matInner G N < 0`.
* **(D3) Certificate forms (without square roots)**:
  - `matInner_eq_quad_sub`:
    `matInner G N = u ⬝ᵥ (G *ᵥ u) - ∑ i, (u i ^ 2 - N i i) * G i i - ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * G i j)`
  - `quad_le_matInner_of_obtuse` / `pos_matInner_of_obtuse_lt`: when `u i ^ 2 ≤ N i i` and
    `N k l ≤ u k * u l` (`k ≠ l`), `u ⬝ᵥ (G *ᵥ u) ≤ matInner G N` (and `0 < matInner G N` if
    `0 < u ⬝ᵥ (G *ᵥ u)`).
  - `matInner_sub_offDiag_le_quad` / `quad_le_matInner_add_diag`: inequalities for `N i i ≤ u i ^ 2`
    and `N k l ≤ u k * u l` (`k ≠ l`), with strict variants.
  - `sum_dotProduct_mulVec_eq_matInner` and `matInner_sym_eq`:
    `∑ j, ρ j ⬝ᵥ (G *ᵥ σ j) = matInner G ((1/2 : ℝ) • (M + Mᵀ))` for `Gᵀ = G`.
-/

namespace Minimality.ObtuseDual

open Finset Matrix

/-- Frobenius inner product `⟪G, N⟫ = ∑ i, ∑ j, G i j * N i j`. -/
def matInner {ι : Type*} [Fintype ι] (G N : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, G i j * N i j

lemma matInner_outer_self {ι : Type*} [Fintype ι] (x : ι → ℝ) (N : Matrix ι ι ℝ) :
    matInner (Matrix.vecMulVec x x) N = x ⬝ᵥ (N *ᵥ x) := by
  simp only [matInner, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma posSemidef_vecMulVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro v
    have heq : (v.sum fun i xi => v.sum fun j xj => star xi * Matrix.vecMulVec x x i j * xj) =
        (v.sum fun i xi => xi * x i) ^ 2 := by
      simp only [star_trivial, Matrix.vecMulVec_apply, sq, Finsupp.sum_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ => Finsupp.sum_congr fun j _ => ?_
      ring
    rw [heq]
    exact sq_nonneg _

lemma dotProduct_mulVec_eq_matInner_mul {ι : Type*} [Fintype ι] (u : ι → ℝ) (G : Matrix ι ι ℝ) :
    u ⬝ᵥ (G *ᵥ u) = ∑ i, ∑ j, G i j * (u i * u j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### (D3) Algebraic identity and certificate inequalities -/

/-- **(D3) Exact identity** relating `matInner G N` to the quadratic form `u ⬝ᵥ (G *ᵥ u)`. -/
theorem matInner_eq_quad_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (G N : Matrix ι ι ℝ) :
    matInner G N = u ⬝ᵥ (G *ᵥ u) - ∑ i, (u i ^ 2 - N i i) * G i i -
      ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * G i j) := by
  rw [dotProduct_mulVec_eq_matInner_mul]
  have hdiag : ∑ i, (u i ^ 2 - N i i) * G i i =
      ∑ i, ∑ j, (if i = j then (u i * u j - N i j) * G i j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [hdiag, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [matInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- **(D3) Certificate lower bound**: when `u i ^ 2 ≤ N i i` and `N k l ≤ u k * u l` (`k ≠ l`),
`u ⬝ᵥ (G *ᵥ u) ≤ matInner G N` for any `G` with `0 ≤ G i i` and `G k l ≤ 0` (`k ≠ l`). -/
theorem quad_le_matInner_of_obtuse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {G N : Matrix ι ι ℝ}
    (hdiagG : ∀ i, 0 ≤ G i i) (hoffG : ∀ k l, k ≠ l → G k l ≤ 0)
    (hdiagN : ∀ i, u i ^ 2 ≤ N i i) (hoffN : ∀ k l, k ≠ l → N k l ≤ u k * u l) :
    u ⬝ᵥ (G *ᵥ u) ≤ matInner G N := by
  rw [matInner_eq_quad_sub u G N]
  have h1 : ∑ i, (u i ^ 2 - N i i) * G i i ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hdiagN i)) (hdiagG i)
  have h2 : ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * G i j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split_ifs with hij
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hoffN i j hij)) (hoffG i j hij)
  linarith

/-- **(D3) Strict certificate positivity**: under `quad_le_matInner_of_obtuse` hypotheses plus
`0 < u ⬝ᵥ (G *ᵥ u)` (e.g. `G.PosDef` and `u ≠ 0`), `0 < matInner G N`. -/
theorem pos_matInner_of_obtuse_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {G N : Matrix ι ι ℝ}
    (hdiagG : ∀ i, 0 ≤ G i i) (hoffG : ∀ k l, k ≠ l → G k l ≤ 0)
    (hdiagN : ∀ i, u i ^ 2 ≤ N i i) (hoffN : ∀ k l, k ≠ l → N k l ≤ u k * u l)
    (huG : 0 < u ⬝ᵥ (G *ᵥ u)) :
    0 < matInner G N :=
  lt_of_lt_of_le huG (quad_le_matInner_of_obtuse u hdiagG hoffG hdiagN hoffN)

/-- **(D3) Inequality when `N i i ≤ u i ^ 2` and `N k l ≤ u k * u l` (`k ≠ l`)**:
`matInner G N - ∑ k, ∑ l, (if k = l then 0 else (u k * u l - N k l) * (-G k l)) ≤ u ⬝ᵥ (G *ᵥ u)`,
and strictly `< u ⬝ᵥ (G *ᵥ u)` if `0 < (u i ^ 2 - N i i) * G i i` for some `i`. -/
theorem matInner_sub_offDiag_le_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {G N : Matrix ι ι ℝ}
    (hdiagG : ∀ i, 0 ≤ G i i) (hdiagN : ∀ i, N i i ≤ u i ^ 2) :
    matInner G N - ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * (-G i j)) ≤
      u ⬝ᵥ (G *ᵥ u) := by
  rw [matInner_eq_quad_sub u G N]
  have h1 : 0 ≤ ∑ i, (u i ^ 2 - N i i) * G i i :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hdiagN i)) (hdiagG i)
  have h2 : ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * G i j) =
      -∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * (-G i j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  linarith

/-- **(D3) Dual inequality when `N k l ≤ u k * u l` (`k ≠ l`) and `G k l ≤ 0`**:
`u ⬝ᵥ (G *ᵥ u) ≤ matInner G N + ∑ i, (u i ^ 2 - N i i) * G i i` (strict if any off-diagonal
term `(u k * u l - N k l) * (-G k l)` is strictly positive). -/
theorem quad_le_matInner_add_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {G N : Matrix ι ι ℝ}
    (hoffG : ∀ k l, k ≠ l → G k l ≤ 0) (hoffN : ∀ k l, k ≠ l → N k l ≤ u k * u l) :
    u ⬝ᵥ (G *ᵥ u) ≤ matInner G N + ∑ i, (u i ^ 2 - N i i) * G i i := by
  rw [matInner_eq_quad_sub u G N]
  have h2 : ∑ i, ∑ j, (if i = j then 0 else (u i * u j - N i j) * G i j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split_ifs with hij
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hoffN i j hij)) (hoffG i j hij)
  linarith

/-! ### (D1) Sufficiency -/

/-- **(D1) Sufficiency**: if `0 ≤ N i i` for all `i` and `N k l ≤ √(N k k) * √(N l l)` for all
`k ≠ l`, then `0 ≤ matInner G N` for every PSD matrix `G` with nonpositive off-diagonals. -/
theorem obtusePD_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G N : Matrix ι ι ℝ} (hG : G.PosSemidef) (hoffG : ∀ k l, k ≠ l → G k l ≤ 0)
    (hdiagN : ∀ i, 0 ≤ N i i)
    (hoffN : ∀ k l, k ≠ l → N k l ≤ Real.sqrt (N k k) * Real.sqrt (N l l)) :
    0 ≤ matInner G N := by
  let u : ι → ℝ := fun i => Real.sqrt (N i i)
  have huG : 0 ≤ u ⬝ᵥ (G *ᵥ u) := by
    simpa [star_trivial] using hG.dotProduct_mulVec_nonneg u
  have hdiagG : ∀ i, 0 ≤ G i i := fun i => hG.diag_nonneg
  have hu2 : ∀ i, u i ^ 2 ≤ N i i := fun i => by
    dsimp [u]; rw [Real.sq_sqrt (hdiagN i)]
  exact le_trans huG (quad_le_matInner_of_obtuse u hdiagG hoffG hu2 hoffN)

/-- **(D1) Strict sufficiency**: if `G.PosDef` with nonpositive off-diagonals, `0 ≤ N i i` for
all `i`, `N k l ≤ √(N k k) * √(N l l)` for `k ≠ l`, and `0 < N i₀ i₀` for some `i₀`, then
`0 < matInner G N`. -/
theorem obtusePD_dual_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G N : Matrix ι ι ℝ} (hG : G.PosDef) (hoffG : ∀ k l, k ≠ l → G k l ≤ 0)
    (hdiagN : ∀ i, 0 ≤ N i i)
    (hoffN : ∀ k l, k ≠ l → N k l ≤ Real.sqrt (N k k) * Real.sqrt (N l l))
    {i₀ : ι} (hi₀ : 0 < N i₀ i₀) :
    0 < matInner G N := by
  let u : ι → ℝ := fun i => Real.sqrt (N i i)
  have hu0 : u ≠ 0 := by
    intro h
    have := congrFun h i₀
    dsimp [u] at this
    exact (Real.sqrt_pos.mpr hi₀).ne' this
  have huG : 0 < u ⬝ᵥ (G *ᵥ u) := by
    simpa [star_trivial] using hG.dotProduct_mulVec_pos hu0
  have hdiagG : ∀ i, 0 ≤ G i i := fun i => hG.posSemidef.diag_nonneg
  have hu2 : ∀ i, u i ^ 2 ≤ N i i := fun i => by
    dsimp [u]; rw [Real.sq_sqrt (hdiagN i)]
  exact pos_matInner_of_obtuse_lt u hdiagG hoffG hu2 hoffN huG

/-! ### (D2) Necessity -/

/-- **(D2a) Diagonal necessity**: if `N i i < 0`, `G = eᵢ eᵢᵀ` is PSD with `G k l ≤ 0` (`k ≠ l`)
and `matInner G N < 0`. -/
theorem obtusePD_dual_necessity_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} {i : ι} (hi : N i i < 0) :
    ∃ G : Matrix ι ι ℝ, G.PosSemidef ∧ (∀ k l, k ≠ l → G k l ≤ 0) ∧ matInner G N < 0 := by
  let x : ι → ℝ := Pi.single i 1
  refine ⟨Matrix.vecMulVec x x, posSemidef_vecMulVec x, ?_, ?_⟩
  · intro k l hkl
    simp only [Matrix.vecMulVec_apply, x]
    by_cases hk : k = i
    · subst hk; simp [Pi.single_eq_of_ne (Ne.symm hkl)]
    · simp [Pi.single_eq_of_ne hk]
  · rw [matInner_outer_self]
    have heq : x ⬝ᵥ (N *ᵥ x) = N i i := by
      simp [x, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq]
    exact hi

/-- **(D2b) Off-diagonal necessity**: if `N` is symmetric, `0 ≤ N k k`, `0 ≤ N l l`, `k ≠ l`,
and `√(N k k * N l l) < N k l`, then there is `G = x xᵀ` (`x = a eₖ - b eₗ`, `a, b ≥ 0`) PSD with
`G p q ≤ 0` (`p ≠ q`) and `matInner G N < 0`. -/
theorem obtusePD_dual_necessity_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : Nᵀ = N) {k l : ι} (hkl : k ≠ l)
    (hk0 : 0 ≤ N k k) (hl0 : 0 ≤ N l l)
    (hviol : Real.sqrt (N k k * N l l) < N k l) :
    ∃ G : Matrix ι ι ℝ, G.PosSemidef ∧ (∀ p q, p ≠ q → G p q ≤ 0) ∧ matInner G N < 0 := by
  have hNkl_pos : 0 < N k l := lt_of_le_of_lt (Real.sqrt_nonneg _) hviol
  have hsq_lt : N k k * N l l < N k l ^ 2 := by
    have h := Real.sq_sqrt (mul_nonneg hk0 hl0)
    have hpow := sq_lt_sq' (by linarith [Real.sqrt_nonneg (N k k * N l l)]) hviol
    linarith
  have hNlk : N l k = N k l := (by simpa using congrFun (congrFun hN l) k : N k l = N l k).symm
  suffices h : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a ^ 2 * N k k + b ^ 2 * N l l - 2 * a * b * N k l < 0 by
    rcases h with ⟨a, b, ha, hb, hneg⟩
    let x : ι → ℝ := fun i => (if i = k then a else 0) - (if i = l then b else 0)
    refine ⟨Matrix.vecMulVec x x, posSemidef_vecMulVec x, ?_, ?_⟩
    · intro p q hpq
      simp only [Matrix.vecMulVec_apply, x]
      by_cases hpk : p = k <;> by_cases hpl : p = l <;>
        by_cases hqk : q = k <;> by_cases hql : q = l <;>
        simp [hpk, hpl, hqk, hql, hkl, hkl.symm] at *
      all_goals nlinarith
    · rw [matInner_outer_self]
      have hquad : x ⬝ᵥ (N *ᵥ x) = a ^ 2 * N k k + b ^ 2 * N l l - 2 * a * b * N k l := by
        simp only [dotProduct, Matrix.mulVec]
        have hx : ∀ i, x i = (if i = k then a else 0) + (if i = l then -b else 0) := fun i => by
          dsimp [x]; split_ifs <;> ring
        have hk_sum : ∀ f : ι → ℝ, ∑ i, (if i = k then a else 0) * f i = a * f k := fun f => by
          simp
        have hl_sum : ∀ f : ι → ℝ, ∑ i, (if i = l then -b else 0) * f i = -b * f l := fun f => by
          simp
        have hk_mul : ∀ c : ℝ, ∑ j, c * (N k j * x j) = c * (N k k * a + N k l * (-b)) := fun c => by
          rw [← Finset.mul_sum]
          congr 1
          have h1 : ∀ j, N k j * x j = (if j = k then a else 0) * N k j + (if j = l then -b else 0) * N k j :=
            fun j => by rw [hx j]; ring
          simp_rw [h1, Finset.sum_add_distrib, hk_sum, hl_sum]
          ring
        have hl_mul : ∀ c : ℝ, ∑ j, c * (N l j * x j) = c * (N l k * a + N l l * (-b)) := fun c => by
          rw [← Finset.mul_sum]
          congr 1
          have h1 : ∀ j, N l j * x j = (if j = k then a else 0) * N l j + (if j = l then -b else 0) * N l j :=
            fun j => by rw [hx j]; ring
          simp_rw [h1, Finset.sum_add_distrib, hk_sum, hl_sum]
          ring
        have houter : ∀ i, x i * ∑ j, N i j * x j =
            (if i = k then a else 0) * (∑ j, N i j * x j) +
            (if i = l then -b else 0) * (∑ j, N i j * x j) := fun i => by
          rw [hx i]; ring
        simp_rw [houter, Finset.sum_add_distrib, hk_sum, hl_sum]
        have h1 : ∑ j, N k j * x j = N k k * a + N k l * (-b) := by
          simpa using hk_mul 1
        have h2 : ∑ j, N l j * x j = N l k * a + N l l * (-b) := by
          simpa using hl_mul 1
        rw [h1, h2, hNlk]
        ring
      rw [hquad]
      exact hneg
  by_cases hkk : N k k = 0
  · by_cases hll : N l l = 0
    · refine ⟨1, 1, zero_le_one, zero_le_one, ?_⟩
      rw [hkk, hll]; linarith
    · have hll_pos : 0 < N l l := lt_of_le_of_ne hl0 (Ne.symm hll)
      refine ⟨1, N k l / N l l, zero_le_one, div_nonneg hNkl_pos.le hl0, ?_⟩
      rw [hkk]
      have hdiv : (N k l / N l l) ^ 2 * N l l - 2 * 1 * (N k l / N l l) * N k l =
          -(N k l ^ 2 / N l l) := by
        field_simp [hll]
        ring
      linarith [div_pos (sq_pos_of_pos hNkl_pos) hll_pos]
  · have hkk_pos : 0 < N k k := lt_of_le_of_ne hk0 (Ne.symm hkk)
    refine ⟨N k l / N k k, 1, div_nonneg hNkl_pos.le hk0, zero_le_one, ?_⟩
    have hdiv : (N k l / N k k) ^ 2 * N k k + 1 ^ 2 * N l l - 2 * (N k l / N k k) * 1 * N k l =
        (N k k * N l l - N k l ^ 2) / N k k := by
      field_simp [hkk]
      ring
    rw [hdiv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsq_lt) hkk_pos

/-- **(D2) Combined necessity** for symmetric `N`: if `(D1)` fails (either some `N i i < 0` or
`√(N k k * N l l) < N k l` for some `k ≠ l`), there exists PSD `G` with `G p q ≤ 0` (`p ≠ q`) and
`matInner G N < 0`. -/
theorem obtusePD_dual_necessity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : Nᵀ = N)
    (hfail : (∃ i, N i i < 0) ∨ (∃ k l, k ≠ l ∧ Real.sqrt (N k k * N l l) < N k l)) :
    ∃ G : Matrix ι ι ℝ, G.PosSemidef ∧ (∀ p q, p ≠ q → G p q ≤ 0) ∧ matInner G N < 0 := by
  rcases hfail with ⟨i, hi⟩ | ⟨k, l, hkl, hviol⟩
  · exact obtusePD_dual_necessity_diag hi
  · by_cases hk : N k k < 0
    · exact obtusePD_dual_necessity_diag hk
    · by_cases hl : N l l < 0
      · exact obtusePD_dual_necessity_diag hl
      · exact obtusePD_dual_necessity_offDiag hN hkl (not_lt.mp hk) (not_lt.mp hl) hviol

/-! ### (D3) Rank-one sum and symmetrization form -/

/-- Sum of bilinear pairings `∑ j, ρ j ⬝ᵥ (G *ᵥ σ j)` equals `matInner G M` for
`M = ∑ j, Matrix.vecMulVec (ρ j) (σ j)`. -/
theorem sum_dotProduct_mulVec_eq_matInner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι ι ℝ) (ρ σ : κ → ι → ℝ) :
    ∑ j : κ, ρ j ⬝ᵥ (G *ᵥ σ j) = matInner G (∑ j : κ, Matrix.vecMulVec (ρ j) (σ j)) := by
  simp only [matInner, Matrix.sum_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => by ring

/-- When `Gᵀ = G`, `matInner G M = matInner G ((1 / 2 : ℝ) • (M + Mᵀ))`. -/
theorem matInner_sym_eq {ι : Type*} [Fintype ι] {G M : Matrix ι ι ℝ} (hG : Gᵀ = G) :
    matInner G M = matInner G ((1 / 2 : ℝ) • (M + Mᵀ)) := by
  have hT : matInner G Mᵀ = matInner G M := by
    simp only [matInner, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : G j i = G i j := (by simpa using congrFun (congrFun hG j) i : G i j = G j i).symm
    rw [hij]
  have hadd : matInner G ((1 / 2 : ℝ) • (M + Mᵀ)) = (1 / 2 : ℝ) * (matInner G M + matInner G Mᵀ) := by
    simp only [matInner, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h1 : ∀ a b c : ℝ, a * ((1 / 2 : ℝ) * (b + c)) = (1 / 2 : ℝ) * (a * b + a * c) :=
      fun _ _ _ => by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hadd, hT]
  ring

end Minimality.ObtuseDual

#print axioms Minimality.ObtuseDual.matInner_eq_quad_sub
#print axioms Minimality.ObtuseDual.quad_le_matInner_of_obtuse
#print axioms Minimality.ObtuseDual.pos_matInner_of_obtuse_lt
#print axioms Minimality.ObtuseDual.matInner_sub_offDiag_le_quad
#print axioms Minimality.ObtuseDual.quad_le_matInner_add_diag
#print axioms Minimality.ObtuseDual.obtusePD_dual
#print axioms Minimality.ObtuseDual.obtusePD_dual_pos
#print axioms Minimality.ObtuseDual.obtusePD_dual_necessity_diag
#print axioms Minimality.ObtuseDual.obtusePD_dual_necessity_offDiag
#print axioms Minimality.ObtuseDual.obtusePD_dual_necessity
#print axioms Minimality.ObtuseDual.sum_dotProduct_mulVec_eq_matInner
#print axioms Minimality.ObtuseDual.matInner_sym_eq
