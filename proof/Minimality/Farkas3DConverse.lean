module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin

@[expose] public section

/-!
# Farkas3DConverse: Converse of Theorem 3D-Farkas & Pointwise Plane-Normal Leaf

Formalizes HT121:
1. **Strict separating half-plane (`exists_tau_of_strict_halfplane`):**
   If `c ⬝ᵥ e = 0` and `∀ k, n k ⬝ᵥ e < 0`, then `τ := R • e` for large `R > 0` satisfies
   `c ⬝ᵥ τ = 0` and `∀ k, n k ⬝ᵥ τ < A k` with no hypotheses on `A`.
2. **2D & 3D Converse of Theorem 3D-Farkas (`farkas_2d_converse`, `farkas_3d_converse`,
   `farkas_3d_row_converse`):**
   For `c ≠ 0` and finitely many `n k` (`k : Fin m`) with `c ⬝ᵥ n k = 0` and `n k ≠ 0`,
   if every positively spanning triple `(i, j, l)` (`w_i, w_j, w_l > 0`) has
   `0 < w_i A_i + w_j A_j + w_l A_l` and every antiparallel pair `n_i + λ • n_j = 0` (`λ > 0`)
   has `0 < A_i + λ A_j`, then `∃ τ, c ⬝ᵥ τ = 0 ∧ ∀ k, n k ⬝ᵥ τ < A k`.
   (Exact converse of `Farkas3D.feasible_implies_farkas`.)
3. **Pointwise Plane-Normal Leaf (`pointwise_planeNormal_leaf`):**
   If `0 < σ_L ⬝ᵥ w_T` for all triple-circuit and antiparallel-pair torque vectors `w_T`,
   then `∃ τ, c ⬝ᵥ τ = 0 ∧ ∀ k, row3D σ_L G (x_minus k) (n k) τ < 0 ∧
     row3D σ_L G (x_plus k) (n k) τ < 0`.
-/

namespace Minimality.Farkas3DConverse

open Matrix
open Minimality.Farkas3D
open Minimality.PlaneNormalSpin

/-! ### 1. Strict separating half-plane (non-spanning case) -/

/-- If `e ∈ c^⊥` strictly separates all `n k` (`n k ⬝ᵥ e < 0`), then `τ = R • e` works
for any `A` with no positivity hypotheses. -/
theorem exists_tau_of_strict_halfplane {m : ℕ} (c e : Fin 3 → ℝ)
    (hc : c ⬝ᵥ e = 0) (n : Fin m → Fin 3 → ℝ) (A : Fin m → ℝ)
    (hsep : ∀ k : Fin m, n k ⬝ᵥ e < 0) :
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧ ∀ k : Fin m, n k ⬝ᵥ τ < A k := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨0, by simp, fun k => Fin.elim0 k⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let R : ℝ := 1 + Finset.sup' Finset.univ hne (fun k => max 0 (-A k / (-(n k ⬝ᵥ e))))
    refine ⟨R • e, ?_, ?_⟩
    · rw [dotProduct_smul, smul_eq_mul, hc, mul_zero]
    · intro k
      have hk_neg : n k ⬝ᵥ e < 0 := hsep k
      have hk_pos : 0 < -(n k ⬝ᵥ e) := neg_pos.mpr hk_neg
      have hsup : max 0 (-A k / (-(n k ⬝ᵥ e))) ≤
          Finset.sup' Finset.univ hne (fun j => max 0 (-A j / (-(n j ⬝ᵥ e)))) :=
        Finset.le_sup' (fun j => max 0 (-A j / (-(n j ⬝ᵥ e)))) (Finset.mem_univ k)
      have hR : -A k / (-(n k ⬝ᵥ e)) < R := by
        dsimp only [R]
        have := le_max_right (0 : ℝ) (-A k / (-(n k ⬝ᵥ e)))
        linarith
      rw [dotProduct_smul, smul_eq_mul]
      have hmul : (-A k / (-(n k ⬝ᵥ e))) * (-(n k ⬝ᵥ e)) < R * (-(n k ⬝ᵥ e)) :=
        mul_lt_mul_of_pos_right hR hk_pos
      have hdiv : (-A k / (-(n k ⬝ᵥ e))) * (-(n k ⬝ᵥ e)) = -A k :=
        div_mul_cancel₀ (-A k) hk_pos.ne'
      rw [hdiv] at hmul
      linarith

/-! ### 2. Elementary 1D strict inequality lemma -/

/-- A finite 1D system `c_r * y < d_r` has a solution `y : ℝ` iff every `c_r = 0` has
`0 < d_r` and every `(c_r > 0, c_s < 0)` pair has `0 < c_r * d_s + (-c_s) * d_r`. -/
theorem exists_y_1d {ι : Type*} [Fintype ι] (c d : ι → ℝ)
    (hzero : ∀ r : ι, c r = 0 → 0 < d r)
    (hpair : ∀ r s : ι, 0 < c r → c s < 0 → 0 < c r * d s + (-c s) * d r) :
    ∃ y : ℝ, ∀ r : ι, c r * y < d r := by
  classical
  let U : Finset ι := Finset.univ.filter (fun r => 0 < c r)
  let L : Finset ι := Finset.univ.filter (fun s => c s < 0)
  by_cases hU : U.Nonempty <;> by_cases hL : L.Nonempty
  · let u := U.inf' hU (fun r => d r / c r)
    let l := L.sup' hL (fun s => d s / c s)
    have hlu : l < u := by
      rcases Finset.exists_mem_eq_sup' hL (fun s => d s / c s) with ⟨s0, hs0, hsl⟩
      rcases Finset.exists_mem_eq_inf' hU (fun r => d r / c r) with ⟨r0, hr0, hru⟩
      have hc_r0 : 0 < c r0 := (Finset.mem_filter.mp hr0).2
      have hc_s0 : c s0 < 0 := (Finset.mem_filter.mp hs0).2
      have hp := hpair r0 s0 hc_r0 hc_s0
      have hneg_s0 : 0 < -c s0 := neg_pos.mpr hc_s0
      have hdiv : d s0 / c s0 < d r0 / c r0 ↔
          0 < c r0 * d s0 + (-c s0) * d r0 := by
        have : d r0 / c r0 - d s0 / c s0 =
            (c r0 * d s0 + (-c s0) * d r0) / (c r0 * (-c s0)) := by
          rw [div_sub_div (d r0) (d s0) hc_r0.ne' hc_s0.ne]
          field_simp [hneg_s0.ne']; ring
        rw [← sub_pos, this]
        exact div_pos_iff_of_pos_right (mul_pos hc_r0 hneg_s0)
      dsimp only [l, u]
      rw [hsl, hru]
      exact hdiv.mpr hp
    refine ⟨(l + u) / 2, fun r => ?_⟩
    rcases lt_trichotomy (c r) 0 with hr_neg | hr_zero | hr_pos
    · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩
      have hle : d r / c r ≤ l := Finset.le_sup' (fun s => d s / c s) hrL
      have hlt : d r / c r < (l + u) / 2 := by linarith
      have hmul := mul_lt_mul_of_neg_left hlt hr_neg
      rwa [mul_div_cancel₀ _ hr_neg.ne] at hmul
    · simpa [hr_zero] using hzero r hr_zero
    · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩
      have hle : u ≤ d r / c r := Finset.inf'_le (fun s => d s / c s) hrU
      have hlt : (l + u) / 2 < d r / c r := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt hr_pos
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at hmul
  · let u := U.inf' hU (fun r => d r / c r)
    refine ⟨u - 1, fun r => ?_⟩
    rcases lt_trichotomy (c r) 0 with hr_neg | hr_zero | hr_pos
    · exfalso; exact hL ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩⟩
    · simpa [hr_zero] using hzero r hr_zero
    · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩
      have hle : u ≤ d r / c r := Finset.inf'_le (fun s => d s / c s) hrU
      have hlt : u - 1 < d r / c r := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt hr_pos
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at hmul
  · let l := L.sup' hL (fun s => d s / c s)
    refine ⟨l + 1, fun r => ?_⟩
    rcases lt_trichotomy (c r) 0 with hr_neg | hr_zero | hr_pos
    · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩
      have hle : d r / c r ≤ l := Finset.le_sup' (fun s => d s / c s) hrL
      have hlt : d r / c r < l + 1 := by linarith
      have hmul := mul_lt_mul_of_neg_left hlt hr_neg
      rwa [mul_div_cancel₀ _ hr_neg.ne] at hmul
    · simpa [hr_zero] using hzero r hr_zero
    · exfalso; exact hU ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩⟩
  · refine ⟨0, fun r => ?_⟩
    rcases lt_trichotomy (c r) 0 with hr_neg | hr_zero | hr_pos
    · exfalso; exact hL ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩⟩
    · simpa [hr_zero] using hzero r hr_zero
    · exfalso; exact hU ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩⟩

/-! ### 3. 2D Converse of Farkas (elementary Fourier-Motzkin + 4-to-3 Carathéodory) -/

/-- 2D determinant `u.1 * v.2 - u.2 * v.1`. -/
def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma cramer_2d (p1 p2 p3 : ℝ × ℝ) :
    cross2 p2 p3 • p1 + cross2 p3 p1 • p2 + cross2 p1 p2 • p3 = (0, 0) := by
  ext <;> simp [cross2] <;> ring

private lemma pos_of_1d_dep3 (s1 s2 s3 A1 A2 A3 c1 c2 c3 : ℝ)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hsum : c1 * s1 + c2 * s2 + c3 * s3 = 0)
    (h12 : s1 * s2 < 0 → 0 < A1 + (-s1 / s2) * A2)
    (h13 : s1 * s3 < 0 → 0 < A1 + (-s1 / s3) * A3)
    (h21 : s2 * s1 < 0 → 0 < A2 + (-s2 / s1) * A1)
    (h23 : s2 * s3 < 0 → 0 < A2 + (-s2 / s3) * A3)
    (h31 : s3 * s1 < 0 → 0 < A3 + (-s3 / s1) * A1)
    (h32 : s3 * s2 < 0 → 0 < A3 + (-s3 / s2) * A2) :
    0 < c1 * A1 + c2 * A2 + c3 * A3 := by
  rcases lt_or_gt_of_ne hs1 with h1n | h1p <;>
  rcases lt_or_gt_of_ne hs2 with h2n | h2p <;>
  rcases lt_or_gt_of_ne hs3 with h3n | h3p
  · nlinarith
  · have hA1 := h13 (mul_neg_of_neg_of_pos h1n h3p)
    have hA2 := h23 (mul_neg_of_neg_of_pos h2n h3p)
    have hc3_eq : c3 = c1 * (-s1 / s3) + c2 * (-s2 / s3) := by field_simp [hs3]; linarith
    rw [hc3_eq]; nlinarith
  · have hA1 := h12 (mul_neg_of_neg_of_pos h1n h2p)
    have hA3 := h32 (mul_neg_of_neg_of_pos h3n h2p)
    have hc2_eq : c2 = c1 * (-s1 / s2) + c3 * (-s3 / s2) := by field_simp [hs2]; linarith
    rw [hc2_eq]; nlinarith
  · have hA2 := h21 (mul_neg_of_pos_of_neg h2p h1n)
    have hA3 := h31 (mul_neg_of_pos_of_neg h3p h1n)
    have hc1_eq : c1 = c2 * (-s2 / s1) + c3 * (-s3 / s1) := by field_simp [hs1]; linarith
    rw [hc1_eq]; nlinarith
  · have hA2 := h21 (mul_neg_of_neg_of_pos h2n h1p)
    have hA3 := h31 (mul_neg_of_neg_of_pos h3n h1p)
    have hc1_eq : c1 = c2 * (-s2 / s1) + c3 * (-s3 / s1) := by field_simp [hs1]; linarith
    rw [hc1_eq]; nlinarith
  · have hA1 := h12 (mul_neg_of_pos_of_neg h1p h2n)
    have hA3 := h32 (mul_neg_of_pos_of_neg h3p h2n)
    have hc2_eq : c2 = c1 * (-s1 / s2) + c3 * (-s3 / s2) := by field_simp [hs2]; linarith
    rw [hc2_eq]; nlinarith
  · have hA1 := h13 (mul_neg_of_pos_of_neg h1p h3n)
    have hA2 := h23 (mul_neg_of_pos_of_neg h2p h3n)
    have hc3_eq : c3 = c1 * (-s1 / s3) + c2 * (-s2 / s3) := by field_simp [hs3]; linarith
    rw [hc3_eq]; nlinarith
  · nlinarith

/-- If `c1 p1 + c2 p2 + c3 p3 = 0` with `c1, c2, c3 ≥ 0` not all zero, and all nonzero
vectors satisfy the antiparallel + triple positivity hypotheses, then `0 < c1 A1 + c2 A2 + c3 A3`. -/
private lemma pos_of_nonneg_dep3 {m : ℕ} (p : Fin m → ℝ × ℝ) (A : Fin m → ℝ)
    (hp : ∀ k, p k ≠ (0, 0))
    (hanti : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → p i + lam • p j = (0, 0) →
      0 < A i + lam * A j)
    (htri : ∀ i j l : Fin m,
      0 < cross2 (p j) (p l) → 0 < cross2 (p l) (p i) → 0 < cross2 (p i) (p j) →
      0 < cross2 (p j) (p l) * A i + cross2 (p l) (p i) * A j + cross2 (p i) (p j) * A l)
    (i j l : Fin m) (c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hnz : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0)
    (hdep : c1 • p i + c2 • p j + c3 • p l = (0, 0)) :
    0 < c1 * A i + c2 * A j + c3 * A l := by
  have hdep1 : c1 * (p i).1 + c2 * (p j).1 + c3 * (p l).1 = 0 := by
    have := congrArg Prod.fst hdep; simpa using this
  have hdep2 : c1 * (p i).2 + c2 * (p j).2 + c3 * (p l).2 = 0 := by
    have := congrArg Prod.snd hdep; simpa using this
  by_cases h1 : c1 = 0
  · subst h1
    have h2 : c2 ≠ 0 := by
      intro h2; subst h2
      rcases hnz with h | h | h
      · exact h rfl
      · exact h rfl
      · have : c3 • p l = (0, 0) := by simpa using hdep
        exact hp l ((smul_eq_zero.mp this).resolve_left h)
    have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2 (Ne.symm h2)
    have h3 : c3 ≠ 0 := by
      intro h3; subst h3
      have : c2 • p j = (0, 0) := by simpa using hdep
      exact hp j ((smul_eq_zero.mp this).resolve_left h2)
    have hc3_pos : 0 < c3 := lt_of_le_of_ne hc3 (Ne.symm h3)
    have ha : p j + (c3 / c2) • p l = (0, 0) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
        rw [show (p j).1 + c3 / c2 * (p l).1 = (0 * (p i).1 + c2 * (p j).1 + c3 * (p l).1) / c2 by
          field_simp [h2]; ring, hdep1, zero_div]
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
        rw [show (p j).2 + c3 / c2 * (p l).2 = (0 * (p i).2 + c2 * (p j).2 + c3 * (p l).2) / c2 by
          field_simp [h2]; ring, hdep2, zero_div]
    have := hanti j l (c3 / c2) (div_pos hc3_pos hc2_pos) ha
    have hmul := mul_pos hc2_pos this
    have : c2 * (A j + c3 / c2 * A l) = 0 * A i + c2 * A j + c3 * A l := by
      field_simp [h2]; ring
    linarith
  · have hc1_pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm h1)
    by_cases h2 : c2 = 0
    · subst h2
      have h3 : c3 ≠ 0 := by
        intro h3; subst h3
        have : c1 • p i = (0, 0) := by simpa using hdep
        exact hp i ((smul_eq_zero.mp this).resolve_left h1)
      have hc3_pos : 0 < c3 := lt_of_le_of_ne hc3 (Ne.symm h3)
      have ha : p i + (c3 / c1) • p l = (0, 0) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
          rw [show (p i).1 + c3 / c1 * (p l).1 = (c1 * (p i).1 + 0 * (p j).1 + c3 * (p l).1) / c1 by
            field_simp [h1]; ring, hdep1, zero_div]
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
          rw [show (p i).2 + c3 / c1 * (p l).2 = (c1 * (p i).2 + 0 * (p j).2 + c3 * (p l).2) / c1 by
            field_simp [h1]; ring, hdep2, zero_div]
      have := hanti i l (c3 / c1) (div_pos hc3_pos hc1_pos) ha
      have hmul := mul_pos hc1_pos this
      have : c1 * (A i + c3 / c1 * A l) = c1 * A i + 0 * A j + c3 * A l := by
        field_simp [h1]; ring
      linarith
    · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2 (Ne.symm h2)
      by_cases h3 : c3 = 0
      · subst h3
        have ha : p i + (c2 / c1) • p j = (0, 0) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
            rw [show (p i).1 + c2 / c1 * (p j).1 = (c1 * (p i).1 + c2 * (p j).1 + 0 * (p l).1) / c1 by
              field_simp [h1]; ring, hdep1, zero_div]
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
            rw [show (p i).2 + c2 / c1 * (p j).2 = (c1 * (p i).2 + c2 * (p j).2 + 0 * (p l).2) / c1 by
              field_simp [h1]; ring, hdep2, zero_div]
        have := hanti i j (c2 / c1) (div_pos hc2_pos hc1_pos) ha
        have hmul := mul_pos hc1_pos this
        have : c1 * (A i + c2 / c1 * A j) = c1 * A i + c2 * A j + 0 * A l := by
          field_simp [h1]; ring
        linarith
      · have hc3_pos : 0 < c3 := lt_of_le_of_ne hc3 (Ne.symm h3)
        let w1 := cross2 (p j) (p l)
        let w2 := cross2 (p l) (p i)
        let w3 := cross2 (p i) (p j)
        have hw12 : c1 * w2 = c2 * w1 := by
          simp only [w1, w2, cross2]
          linear_combination -(p l).2 * hdep1 + (p l).1 * hdep2
        have hw13 : c1 * w3 = c3 * w1 := by
          simp only [w1, w3, cross2]
          linear_combination (p j).2 * hdep1 - (p j).1 * hdep2
        rcases lt_trichotomy w1 0 with hw1_neg | hw1_zero | hw1_pos
        · have hw2_neg : w2 < 0 := by nlinarith
          have hw3_neg : w3 < 0 := by nlinarith
          have hw1' : 0 < cross2 (p l) (p j) := by simp only [w1, cross2] at hw1_neg ⊢; linarith
          have hw2' : 0 < cross2 (p j) (p i) := by simp only [w3, cross2] at hw3_neg ⊢; linarith
          have hw3' : 0 < cross2 (p i) (p l) := by simp only [w2, cross2] at hw2_neg ⊢; linarith
          have hpos := htri i l j hw1' hw2' hw3'
          have hid : c1 * (cross2 (p l) (p j) * A i + cross2 (p j) (p i) * A l +
              cross2 (p i) (p l) * A j) =
              (-w1) * (c1 * A i + c2 * A j + c3 * A l) := by
            simp only [w1, cross2] at hw12 hw13 ⊢
            have hw12' : c1 * ((p l).1 * (p i).2 - (p l).2 * (p i).1) =
                c2 * ((p j).1 * (p l).2 - (p j).2 * (p l).1) := hw12
            have hw13' : c1 * ((p i).1 * (p j).2 - (p i).2 * (p j).1) =
                c3 * ((p j).1 * (p l).2 - (p j).2 * (p l).1) := hw13
            linear_combination -(A j) * hw12' - (A l) * hw13'
          have hmul := mul_pos hc1_pos hpos
          rw [hid] at hmul
          nlinarith
        · have hw2_zero : w2 = 0 := by nlinarith
          have hw3_zero : w3 = 0 := by nlinarith
          by_cases hpi1 : (p i).1 = 0
          · have hpi2 : (p i).2 ≠ 0 := fun h => hp i (Prod.ext hpi1 h)
            have hpj1 : (p j).1 = 0 := by
              have : (p i).1 * (p j).2 - (p i).2 * (p j).1 = 0 := hw3_zero
              rw [hpi1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at this
              exact this.resolve_left hpi2
            have hpl1 : (p l).1 = 0 := by
              have : (p l).1 * (p i).2 - (p l).2 * (p i).1 = 0 := hw2_zero
              rw [hpi1, mul_zero, sub_zero, mul_eq_zero] at this
              exact this.resolve_right hpi2
            have hpj2 : (p j).2 ≠ 0 := fun h => hp j (Prod.ext hpj1 h)
            have hpl2 : (p l).2 ≠ 0 := fun h => hp l (Prod.ext hpl1 h)
            have hpair2 : ∀ a b : Fin m, (p a).1 = 0 → (p b).1 = 0 →
                (p a).2 * (p b).2 < 0 → 0 < A a + (-(p a).2 / (p b).2) * A b := by
              intro a b ha1 hb1 hneg
              have hb2_ne : (p b).2 ≠ 0 := by
                intro h; rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
              have hlam' : 0 < -(p a).2 / (p b).2 := by
                have hb2_sq : 0 < (p b).2 * (p b).2 := mul_self_pos.mpr hb2_ne
                have heq : -(p a).2 / (p b).2 = -((p a).2 * (p b).2) / ((p b).2 * (p b).2) := by
                  field_simp [hb2_ne]
                rw [heq]
                exact div_pos (neg_pos.mpr hneg) hb2_sq
              refine hanti a b (-(p a).2 / (p b).2) hlam' ?_
              ext
              · simp [ha1, hb1]
              · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
                rw [div_mul_cancel₀ _ hb2_ne]; ring
            exact pos_of_1d_dep3 (p i).2 (p j).2 (p l).2 (A i) (A j) (A l) c1 c2 c3
              hpi2 hpj2 hpl2 hc1_pos hc2_pos hc3_pos hdep2
              (hpair2 i j hpi1 hpj1) (hpair2 i l hpi1 hpl1)
              (hpair2 j i hpj1 hpi1) (hpair2 j l hpj1 hpl1)
              (hpair2 l i hpl1 hpi1) (hpair2 l j hpl1 hpj1)
          · have hpj1 : (p j).1 ≠ 0 := by
              intro h
              have : (p i).1 * (p j).2 = 0 := by
                have hw := hw3_zero; simp only [w3, cross2, h, mul_zero, sub_zero] at hw; exact hw
              exact hp j (Prod.ext h ((mul_eq_zero.mp this).resolve_left hpi1))
            have hpl1 : (p l).1 ≠ 0 := by
              intro h
              have : (p l).2 * (p i).1 = 0 := by
                have hw := hw2_zero; simp only [w2, cross2, h, zero_mul, zero_sub, neg_eq_zero] at hw; exact hw
              exact hp l (Prod.ext h ((mul_eq_zero.mp this).resolve_right hpi1))
            have hij : (p i).1 * (p j).2 = (p i).2 * (p j).1 := by
              simp [w3, cross2] at hw3_zero; linarith
            have hil : (p i).1 * (p l).2 = (p i).2 * (p l).1 := by
              simp [w2, cross2] at hw2_zero; linarith
            have hjl : (p j).1 * (p l).2 = (p j).2 * (p l).1 := by
              simp [w1, cross2] at hw1_zero; linarith
            have hpair1 : ∀ a b : Fin m, (p a).1 * (p b).2 = (p a).2 * (p b).1 →
                (p a).1 * (p b).1 < 0 → 0 < A a + (-(p a).1 / (p b).1) * A b := by
              intro a b hcoll hneg
              have hb1 : (p b).1 ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
              have hlam : 0 < -(p a).1 / (p b).1 := by
                have heq : -(p a).1 / (p b).1 = -((p a).1 * (p b).1) / ((p b).1 * (p b).1) := by
                  field_simp [hb1]
                rw [heq]; exact div_pos (neg_pos.mpr hneg) (mul_self_pos.mpr hb1)
              refine hanti a b (-(p a).1 / (p b).1) hlam ?_
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
                rw [div_mul_cancel₀ _ hb1]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
                rw [show (p a).2 + -(p a).1 / (p b).1 * (p b).2 =
                    ((p a).2 * (p b).1 - (p a).1 * (p b).2) / (p b).1 by field_simp [hb1]; ring,
                  sub_eq_zero.mpr hcoll.symm, zero_div]
            exact pos_of_1d_dep3 (p i).1 (p j).1 (p l).1 (A i) (A j) (A l) c1 c2 c3
              hpi1 hpj1 hpl1 hc1_pos hc2_pos hc3_pos hdep1
              (hpair1 i j hij) (hpair1 i l hil)
              (hpair1 j i (by linarith)) (hpair1 j l hjl)
              (hpair1 l i (by linarith)) (hpair1 l j (by linarith))
        · have hw2_pos : 0 < w2 := by nlinarith
          have hw3_pos : 0 < w3 := by nlinarith
          have hpos := htri i j l hw1_pos hw2_pos hw3_pos
          have hid : c1 * (w1 * A i + w2 * A j + w3 * A l) =
              w1 * (c1 * A i + c2 * A j + c3 * A l) := by
            linear_combination (A j) * hw12 + (A l) * hw13
          have hmul := mul_pos hc1_pos hpos
          rw [hid] at hmul
          nlinarith

/-- 2D Converse of Farkas: if all antiparallel pairs and positively spanning triples have
positive Farkas functional, then `∃ x y : ℝ, ∀ k, (p k).1 * x + (p k).2 * y < A k`. -/
theorem farkas_2d_converse {m : ℕ} (p : Fin m → ℝ × ℝ) (A : Fin m → ℝ)
    (hp : ∀ k, p k ≠ (0, 0))
    (hanti : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → p i + lam • p j = (0, 0) →
      0 < A i + lam * A j)
    (htri : ∀ i j l : Fin m,
      0 < cross2 (p j) (p l) → 0 < cross2 (p l) (p i) → 0 < cross2 (p i) (p j) →
      0 < cross2 (p j) (p l) * A i + cross2 (p l) (p i) * A j + cross2 (p i) (p j) * A l) :
    ∃ x y : ℝ, ∀ k : Fin m, (p k).1 * x + (p k).2 * y < A k := by
  -- Step 1: Project out `x` to get a 1D system in `y` indexed by `Fin m ⊕ (Fin m × Fin m)`
  let c1d : Fin m ⊕ (Fin m × Fin m) → ℝ
    | Sum.inl k => if (p k).1 = 0 then (p k).2 else 0
    | Sum.inr (i, j) =>
        if 0 < (p i).1 ∧ (p j).1 < 0 then cross2 (p i) (p j) else 0
  let d1d : Fin m ⊕ (Fin m × Fin m) → ℝ
    | Sum.inl k => if (p k).1 = 0 then A k else 1
    | Sum.inr (i, j) =>
        if 0 < (p i).1 ∧ (p j).1 < 0 then (p i).1 * A j + (-(p j).1) * A i else 1
  have hzero1d : ∀ r, c1d r = 0 → 0 < d1d r := by
    rintro (k | ⟨i, j⟩) hr
    · simp only [c1d] at hr
      split_ifs at hr with hk
      · have hpk2 : (p k).2 ≠ 0 := fun h => hp k (Prod.ext hk h)
        exact absurd hr hpk2
      · simp [d1d, hk]
    · simp only [c1d] at hr
      split_ifs at hr with hij
      · have ha : p i + ((p i).1 / (-(p j).1)) • p j = (0, 0) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
            field_simp [hij.2.ne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
            rw [show (p i).2 + (p i).1 / -(p j).1 * (p j).2 =
                -((p i).1 * (p j).2 - (p i).2 * (p j).1) / (p j).1 by
              field_simp [hij.2.ne]; ring]
            simp only [cross2] at hr
            rw [hr, neg_zero, zero_div]
        have hpos := hanti i j ((p i).1 / (-(p j).1))
          (div_pos hij.1 (neg_pos.mpr hij.2)) ha
        have hmul := mul_pos (neg_pos.mpr hij.2) hpos
        simp only [d1d, ite_eq_left hij]
        have : -(p j).1 * (A i + (p i).1 / -(p j).1 * A j) =
            (p i).1 * A j + -(p j).1 * A i := by
          field_simp [hij.2.ne]; ring
        linarith
      · simp [d1d, hij]
  have hpair1d : ∀ r s, 0 < c1d r → c1d s < 0 → 0 < c1d r * d1d s + (-c1d s) * d1d r := by
    rintro (k | ⟨i, j⟩) (l | ⟨i', j'⟩) hr hs
    · -- Z vs Z
      simp only [c1d] at hr hs
      split_ifs at hr hs with hk hl <;> try (exfalso; linarith)
      simp only [c1d, d1d, ite_eq_left hk, ite_eq_left hl]
      have h := pos_of_nonneg_dep3 p A hp hanti htri k l k (-(p l).2) (p k).2 0
        (neg_pos.mpr hs).le hr.le (le_refl 0) (Or.inl (neg_pos.mpr hs).ne') (by
          ext
          · simp [hk, hl]
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]; ring)
      linarith
    · -- Z vs (P, N)
      simp only [c1d] at hr hs
      split_ifs at hr hs with hk hij <;> try (exfalso; linarith)
      simp only [c1d, d1d, ite_eq_left hk, ite_eq_left hij]
      have hw1 : 0 < cross2 (p k) (p j') := by
        simp only [cross2, hk, zero_mul, zero_sub]
        nlinarith [mul_pos hr (neg_pos.mpr hij.2)]
      have hw2 : 0 < cross2 (p j') (p i') := by simp [cross2] at hs ⊢; linarith
      have hw3 : 0 < cross2 (p i') (p k) := by simp [cross2, hk]; exact mul_pos hij.1 hr
      have htri' := htri i' k j' hw1 hw2 hw3
      simp only [cross2, hk] at htri'
      simp only [cross2]
      linarith
    · -- (P, N) vs Z
      simp only [c1d] at hr hs
      split_ifs at hr hs with hij hl <;> try (exfalso; linarith)
      simp only [c1d, d1d, ite_eq_left hij, ite_eq_left hl]
      have hw1 : 0 < cross2 (p j) (p l) := by simp [cross2, hl]; exact mul_pos_of_neg_of_neg hij.2 hs
      have hw2 : 0 < cross2 (p l) (p i) := by
        simp only [cross2, hl, mul_zero, zero_sub]
        nlinarith [mul_pos (neg_pos.mpr hs) hij.1]
      have hw3 : 0 < cross2 (p i) (p j) := hr
      have htri' := htri i j l hw1 hw2 hw3
      simp only [cross2, hl] at htri'
      simp only [cross2]
      linarith
    · -- (P, N) vs (P, N): 4-vector Carathéodory step
      simp only [c1d] at hr hs
      split_ifs at hr hs with hij hij' <;> try (exfalso; linarith)
      simp only [c1d, d1d, ite_eq_left hij, ite_eq_left hij']
      let alpha := cross2 (p i) (p j) * (p i').1
      let beta := cross2 (p i) (p j) * (-(p j').1)
      let gamma := (-cross2 (p i') (p j')) * (p i).1
      let delta := (-cross2 (p i') (p j')) * (-(p j).1)
      have ha_pos : 0 < alpha := mul_pos hr hij'.1
      have hb_pos : 0 < beta := mul_pos hr (neg_pos.mpr hij'.2)
      have hg_pos : 0 < gamma := mul_pos (neg_pos.mpr hs) hij.1
      have hd_pos : 0 < delta := mul_pos (neg_pos.mpr hs) (neg_pos.mpr hij.2)
      have hsum4 : alpha • p j' + beta • p i' + gamma • p j + delta • p i = (0, 0) := by
        ext
        · simp [alpha, beta, gamma, delta]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, alpha, beta, gamma, delta]
          simp only [cross2]
          ring
      have htarget : cross2 (p i) (p j) * ((p i').1 * A j' + -(p j').1 * A i') +
          (-cross2 (p i') (p j')) * ((p i).1 * A j + -(p j).1 * A i) =
          alpha * A j' + beta * A i' + gamma * A j + delta * A i := by
        simp only [alpha, beta, gamma, delta]; ring
      rw [htarget]
      rcases lt_trichotomy (cross2 (p i) (p j')) 0 with hij'_neg | hij'_zero | hij'_pos
      · -- Subcase A: cross2 (p i) (p j') < 0 -> (i, j, j') is positively spanning
        let w_i := cross2 (p j) (p j')
        let w_j := cross2 (p j') (p i)
        let w_j' := cross2 (p i) (p j)
        have hw_j : 0 < w_j := by simp [w_j, cross2] at hij'_neg ⊢; linarith
        have hw_j' : 0 < w_j' := hr
        have hw_i : 0 < w_i := by
          -- since p i.1 > 0, p j.1 < 0, p j'.1 < 0, cross2(i, j) > 0, cross2(i, j') < 0
          have hmul : (p i).1 * w_i = (-(p j').1) * w_j' + (-(p j).1) * w_j := by
            simp only [w_i, w_j, w_j', cross2]; ring
          nlinarith
        have htri_ijj' := htri i j j' hw_i hw_j hw_j'
        let t := min (delta / w_i) (min (gamma / w_j) (alpha / w_j'))
        have ht_pos : 0 < t := lt_min (div_pos hd_pos hw_i)
          (lt_min (div_pos hg_pos hw_j) (div_pos ha_pos hw_j'))
        have hda : 0 ≤ delta - t * w_i := by
          have := min_le_left (delta / w_i) (min (gamma / w_j) (alpha / w_j'))
          have : t * w_i ≤ (delta / w_i) * w_i := mul_le_mul_of_nonneg_right this hw_i.le
          rwa [div_mul_cancel₀ _ hw_i.ne', ← sub_nonneg] at this
        have hga : 0 ≤ gamma - t * w_j := by
          have := le_trans (min_le_right (delta / w_i) _) (min_le_left (gamma / w_j) (alpha / w_j'))
          have : t * w_j ≤ (gamma / w_j) * w_j := mul_le_mul_of_nonneg_right this hw_j.le
          rwa [div_mul_cancel₀ _ hw_j.ne', ← sub_nonneg] at this
        have haa : 0 ≤ alpha - t * w_j' := by
          have := le_trans (min_le_right (delta / w_i) _) (min_le_right (gamma / w_j) (alpha / w_j'))
          have : t * w_j' ≤ (alpha / w_j') * w_j' := mul_le_mul_of_nonneg_right this hw_j'.le
          rwa [div_mul_cancel₀ _ hw_j'.ne', ← sub_nonneg] at this
        have hcr_ijj' : w_i • p i + w_j • p j + w_j' • p j' = (0, 0) :=
          cramer_2d (p i) (p j) (p j')
        have hrem : (delta - t * w_i) • p i + (gamma - t * w_j) • p j +
            (alpha - t * w_j') • p j' + beta • p i' = (0, 0) := by
          ext
          · have h1 := congrArg Prod.fst hsum4; have h2 := congrArg Prod.fst hcr_ijj'
            simp at h1 h2 ⊢; linear_combination h1 - t * h2
          · have h1 := congrArg Prod.snd hsum4; have h2 := congrArg Prod.snd hcr_ijj'
            simp at h1 h2 ⊢; linear_combination h1 - t * h2
        have hrem_pos : 0 < (delta - t * w_i) * A i + (gamma - t * w_j) * A j +
            (alpha - t * w_j') * A j' + beta * A i' := by
          by_cases hd0 : delta - t * w_i = 0
          · rw [hd0, zero_mul, zero_add]
            rw [hd0, zero_smul, zero_add] at hrem
            exact pos_of_nonneg_dep3 p A hp hanti htri j j' i'
              (gamma - t * w_j) (alpha - t * w_j') beta hga haa hb_pos.le
              (Or.inr (Or.inr hb_pos.ne')) hrem
          · by_cases hg0 : gamma - t * w_j = 0
            · rw [hg0, zero_mul, add_zero]
              rw [hg0, zero_smul, add_zero] at hrem
              exact pos_of_nonneg_dep3 p A hp hanti htri i j' i'
                (delta - t * w_i) (alpha - t * w_j') beta hda haa hb_pos.le
                (Or.inl hd0) hrem
            · have ha0 : alpha - t * w_j' = 0 := by
                have hmin : t = delta / w_i ∨ t = gamma / w_j ∨ t = alpha / w_j' := by
                  rcases min_cases (delta / w_i) (min (gamma / w_j) (alpha / w_j')) with
                    ⟨h, _⟩ | ⟨h, _⟩
                  · exact Or.inl h
                  · rcases min_cases (gamma / w_j) (alpha / w_j') with ⟨h', _⟩ | ⟨h', _⟩
                    · exact Or.inr (Or.inl (h.trans h'))
                    · exact Or.inr (Or.inr (h.trans h'))
                rcases hmin with h | h | h
                · exfalso; apply hd0; rw [h, div_mul_cancel₀ _ hw_i.ne', sub_self]
                · exfalso; apply hg0; rw [h, div_mul_cancel₀ _ hw_j.ne', sub_self]
                · rw [h, div_mul_cancel₀ _ hw_j'.ne', sub_self]
              rw [ha0, zero_mul, add_zero]
              rw [ha0, zero_smul, add_zero] at hrem
              exact pos_of_nonneg_dep3 p A hp hanti htri i j i'
                (delta - t * w_i) (gamma - t * w_j) beta hda hga hb_pos.le
                (Or.inl hd0) hrem
        nlinarith [mul_pos ht_pos htri_ijj']
      · -- Subcase B: cross2 (p i) (p j') = 0 -> (i, j') is antiparallel
        have lam_pos : 0 < (p i).1 / (-(p j').1) := div_pos hij.1 (neg_pos.mpr hij'.2)
        have ha_ij' : p i + ((p i).1 / (-(p j').1)) • p j' = (0, 0) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
            field_simp [hij'.2.ne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
            rw [show (p i).2 + (p i).1 / -(p j').1 * (p j').2 =
                -((p i).1 * (p j').2 - (p i).2 * (p j').1) / (p j').1 by
              field_simp [hij'.2.ne]; ring]
            simp only [cross2] at hij'_zero
            rw [hij'_zero, neg_zero, zero_div]
        have hA_ij' := hanti i j' ((p i).1 / (-(p j').1)) lam_pos ha_ij'
        let lam := (p i).1 / (-(p j').1)
        let t := min delta (alpha / lam)
        have ht_pos : 0 < t := lt_min hd_pos (div_pos ha_pos lam_pos)
        have hda : 0 ≤ delta - t := sub_nonneg.mpr (min_le_left _ _)
        have haa : 0 ≤ alpha - t * lam := by
          have := mul_le_mul_of_nonneg_right (min_le_right delta (alpha / lam)) lam_pos.le
          rwa [div_mul_cancel₀ _ lam_pos.ne', ← sub_nonneg] at this
        have hrem : beta • p i' + gamma • p j + (delta - t) • p i + (alpha - t * lam) • p j' =
            (0, 0) := by
          ext
          · have h1 := congrArg Prod.fst hsum4; have h2 := congrArg Prod.fst ha_ij'
            simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at h1 h2 ⊢
            change beta * (p i').1 + gamma * (p j).1 + (delta - t) * (p i).1 + (alpha - t * lam) * (p j').1 = 0
            dsimp only [lam]
            linear_combination h1 - t * h2
          · have h1 := congrArg Prod.snd hsum4; have h2 := congrArg Prod.snd ha_ij'
            simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul] at h1 h2 ⊢
            change beta * (p i').2 + gamma * (p j).2 + (delta - t) * (p i).2 + (alpha - t * lam) * (p j').2 = 0
            dsimp only [lam]
            linear_combination h1 - t * h2
        have hrem_pos : 0 < beta * A i' + gamma * A j + (delta - t) * A i +
            (alpha - t * lam) * A j' := by
          rcases min_cases delta (alpha / lam) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
          · have hd0 : delta - t = 0 := by dsimp only [t]; rw [ht_eq, sub_self]
            rw [hd0, zero_mul, add_zero]
            rw [hd0, zero_smul, add_zero] at hrem
            exact pos_of_nonneg_dep3 p A hp hanti htri i' j j'
              beta gamma (alpha - t * lam) hb_pos.le hg_pos.le haa
              (Or.inl hb_pos.ne') hrem
          · have ha0 : alpha - t * lam = 0 := by
              dsimp only [t]; rw [ht_eq, div_mul_cancel₀ _ lam_pos.ne', sub_self]
            rw [ha0, zero_mul, add_zero]
            rw [ha0, zero_smul, add_zero] at hrem
            exact pos_of_nonneg_dep3 p A hp hanti htri i' j i
              beta gamma (delta - t) hb_pos.le hg_pos.le hda
              (Or.inl hb_pos.ne') hrem
        have hA_ij'' : 0 < A i + lam * A j' := hA_ij'
        nlinarith [mul_pos ht_pos hA_ij'']
      · -- Subcase C: cross2 (p i) (p j') > 0 -> (i, i', j') is positively spanning
        let w_i := cross2 (p i') (p j')
        let w_i' := cross2 (p j') (p i)
        let w_j' := cross2 (p i) (p i')
        -- Wait: cross2 (p i') (p j') < 0! So swap i' and j': (i, j', i')!
        let u_i := cross2 (p j') (p i')
        let u_j' := cross2 (p i') (p i)
        let u_i' := cross2 (p i) (p j')
        have hu_i : 0 < u_i := by simp [u_i, cross2] at hs ⊢; linarith
        have hu_i' : 0 < u_i' := hij'_pos
        have hu_j' : 0 < u_j' := by
          have hmul : (-(p j').1) * u_j' = (p i).1 * u_i + (p i').1 * u_i' := by
            simp only [u_j', u_i, u_i', cross2]; ring
          nlinarith [neg_pos.mpr hij'.2]
        have htri_ij'i' := htri i j' i' hu_i hu_j' hu_i'
        let t := min (delta / u_i) (min (alpha / u_j') (beta / u_i'))
        have ht_pos : 0 < t := lt_min (div_pos hd_pos hu_i)
          (lt_min (div_pos ha_pos hu_j') (div_pos hb_pos hu_i'))
        have hda : 0 ≤ delta - t * u_i := by
          have := min_le_left (delta / u_i) (min (alpha / u_j') (beta / u_i'))
          have : t * u_i ≤ (delta / u_i) * u_i := mul_le_mul_of_nonneg_right this hu_i.le
          rwa [div_mul_cancel₀ _ hu_i.ne', ← sub_nonneg] at this
        have haa : 0 ≤ alpha - t * u_j' := by
          have := le_trans (min_le_right (delta / u_i) _) (min_le_left (alpha / u_j') (beta / u_i'))
          have : t * u_j' ≤ (alpha / u_j') * u_j' := mul_le_mul_of_nonneg_right this hu_j'.le
          rwa [div_mul_cancel₀ _ hu_j'.ne', ← sub_nonneg] at this
        have hba : 0 ≤ beta - t * u_i' := by
          have := le_trans (min_le_right (delta / u_i) _) (min_le_right (alpha / u_j') (beta / u_i'))
          have : t * u_i' ≤ (beta / u_i') * u_i' := mul_le_mul_of_nonneg_right this hu_i'.le
          rwa [div_mul_cancel₀ _ hu_i'.ne', ← sub_nonneg] at this
        have hcr_ij'i' : u_i • p i + u_j' • p j' + u_i' • p i' = (0, 0) :=
          cramer_2d (p i) (p j') (p i')
        have hrem : (delta - t * u_i) • p i + (alpha - t * u_j') • p j' +
            (beta - t * u_i') • p i' + gamma • p j = (0, 0) := by
          ext
          · have h1 := congrArg Prod.fst hsum4; have h2 := congrArg Prod.fst hcr_ij'i'
            simp at h1 h2 ⊢; linear_combination h1 - t * h2
          · have h1 := congrArg Prod.snd hsum4; have h2 := congrArg Prod.snd hcr_ij'i'
            simp at h1 h2 ⊢; linear_combination h1 - t * h2
        have hrem_pos : 0 < (delta - t * u_i) * A i + (alpha - t * u_j') * A j' +
            (beta - t * u_i') * A i' + gamma * A j := by
          by_cases hd0 : delta - t * u_i = 0
          · rw [hd0, zero_mul, zero_add]
            rw [hd0, zero_smul, zero_add] at hrem
            exact pos_of_nonneg_dep3 p A hp hanti htri j' i' j
              (alpha - t * u_j') (beta - t * u_i') gamma haa hba hg_pos.le
              (Or.inr (Or.inr hg_pos.ne')) hrem
          · by_cases ha0 : alpha - t * u_j' = 0
            · rw [ha0, zero_mul, add_zero]
              rw [ha0, zero_smul, add_zero] at hrem
              exact pos_of_nonneg_dep3 p A hp hanti htri i i' j
                (delta - t * u_i) (beta - t * u_i') gamma hda hba hg_pos.le
                (Or.inl hd0) hrem
            · have hb0 : beta - t * u_i' = 0 := by
                have hmin : t = delta / u_i ∨ t = alpha / u_j' ∨ t = beta / u_i' := by
                  rcases min_cases (delta / u_i) (min (alpha / u_j') (beta / u_i')) with
                    ⟨h, _⟩ | ⟨h, _⟩
                  · exact Or.inl h
                  · rcases min_cases (alpha / u_j') (beta / u_i') with ⟨h', _⟩ | ⟨h', _⟩
                    · exact Or.inr (Or.inl (h.trans h'))
                    · exact Or.inr (Or.inr (h.trans h'))
                rcases hmin with h | h | h
                · exfalso; apply hd0; rw [h, div_mul_cancel₀ _ hu_i.ne', sub_self]
                · exfalso; apply ha0; rw [h, div_mul_cancel₀ _ hu_j'.ne', sub_self]
                · rw [h, div_mul_cancel₀ _ hu_i'.ne', sub_self]
              rw [hb0, zero_mul, add_zero]
              rw [hb0, zero_smul, add_zero] at hrem
              exact pos_of_nonneg_dep3 p A hp hanti htri i j' j
                (delta - t * u_i) (alpha - t * u_j') gamma hda haa hg_pos.le
                (Or.inl hd0) hrem
        nlinarith [mul_pos ht_pos htri_ij'i']
  -- Step 2: Get `y` from `exists_y_1d`, then get `x` from `exists_y_1d`!
  obtain ⟨y, hy⟩ := exists_y_1d c1d d1d hzero1d hpair1d
  have hzero_x : ∀ k : Fin m, (p k).1 = 0 → 0 < A k - (p k).2 * y := by
    intro k hk
    have h1 := hy (Sum.inl k)
    simp only [c1d, d1d, ite_eq_left hk] at h1
    linarith
  have hpair_x : ∀ i j : Fin m, 0 < (p i).1 → (p j).1 < 0 →
      0 < (p i).1 * (A j - (p j).2 * y) + (-(p j).1) * (A i - (p i).2 * y) := by
    intro i j hi hj
    have hij : 0 < (p i).1 ∧ (p j).1 < 0 := ⟨hi, hj⟩
    have h1 := hy (Sum.inr (i, j))
    simp only [c1d, d1d, ite_eq_left hij, cross2] at h1
    linarith
  obtain ⟨x, hx⟩ := exists_y_1d (fun k => (p k).1) (fun k => A k - (p k).2 * y) hzero_x hpair_x
  exact ⟨x, y, fun k => by linarith [hx k]⟩

/-! ### 4. 3D Converse of Theorem 3D-Farkas -/

private lemma exists_perp_basis (c : Fin 3 → ℝ) (hc : c ≠ 0) :
    ∃ u v : Fin 3 → ℝ, c ⬝ᵥ u = 0 ∧ c ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0 ∧
      0 < u ⬝ᵥ u ∧ 0 < v ⬝ᵥ v ∧ 0 < det3 u v c := by
  have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    ext k; fin_cases k <;> simp [h]
  rcases hne with h0 | h1 | h2
  · refine ⟨![-c 1, c 0, 0], cross3 c ![-c 1, c 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dotProduct_fin3]; simp; ring
    · exact dotProduct_cross3_self_left c _
    · exact dotProduct_cross3_self_right c _
    · simp only [dotProduct_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (c 1)]
    · simp only [dotProduct_fin3, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (c 1), mul_self_nonneg (c 2),
        mul_self_nonneg (c 0 * c 0 + c 1 * c 1)]
    · simp only [det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcc : 0 < c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
        nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (c 1), mul_self_nonneg (c 2)]
      have huu : 0 < (-c 1) * (-c 1) + c 0 * c 0 := by
        nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (c 1)]
      calc 0 < (c 0 * c 0 + c 1 * c 1 + c 2 * c 2) * ((-c 1) * (-c 1) + c 0 * c 0) :=
            mul_pos hcc huu
        _ = _ := by ring
  · refine ⟨![0, -c 2, c 1], cross3 c ![0, -c 2, c 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dotProduct_fin3]; simp; ring
    · exact dotProduct_cross3_self_left c _
    · exact dotProduct_cross3_self_right c _
    · simp only [dotProduct_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (c 2)]
    · simp only [dotProduct_fin3, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (c 0), mul_self_nonneg (c 2)]
    · simp only [det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcc : 0 < c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
        nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (c 0), mul_self_nonneg (c 2)]
      have huu : 0 < (-c 2) * (-c 2) + c 1 * c 1 := by
        nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (c 2)]
      calc 0 < (c 0 * c 0 + c 1 * c 1 + c 2 * c 2) * ((-c 2) * (-c 2) + c 1 * c 1) :=
            mul_pos hcc huu
        _ = _ := by ring
  · refine ⟨![c 2, 0, -c 0], cross3 c ![c 2, 0, -c 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dotProduct_fin3]; simp; ring
    · exact dotProduct_cross3_self_left c _
    · exact dotProduct_cross3_self_right c _
    · simp only [dotProduct_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h2, mul_self_nonneg (c 0)]
    · simp only [dotProduct_fin3, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [mul_self_pos.mpr h2, mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
    · simp only [det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcc : 0 < c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
        nlinarith [mul_self_pos.mpr h2, mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
      have huu : 0 < c 2 * c 2 + (-c 0) * (-c 0) := by
        nlinarith [mul_self_pos.mpr h2, mul_self_nonneg (c 0)]
      calc 0 < (c 0 * c 0 + c 1 * c 1 + c 2 * c 2) * (c 2 * c 2 + (-c 0) * (-c 0)) :=
            mul_pos hcc huu
        _ = _ := by ring

private lemma det3_smul_eq (u v c r : Fin 3 → ℝ) :
    det3 u v c • r =
      (r ⬝ᵥ u) • cross3 v c + (r ⬝ᵥ v) • cross3 c u + (r ⬝ᵥ c) • cross3 u v := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [det3_eq, dotProduct_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma perp_expand {c u v n : Fin 3 → ℝ}
    (hc : c ⬝ᵥ n = 0) (hcu : c ⬝ᵥ u = 0) (hcv : c ⬝ᵥ v = 0)
    (huv : u ⬝ᵥ v = 0) (huu : 0 < u ⬝ᵥ u) (hvv : 0 < v ⬝ᵥ v) (hdet : 0 < det3 u v c) :
    n = ((n ⬝ᵥ u) / (u ⬝ᵥ u)) • u + ((n ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
  let a := (n ⬝ᵥ u) / (u ⬝ᵥ u)
  let b := (n ⬝ᵥ v) / (v ⬝ᵥ v)
  let r := n - (a • u + b • v)
  have hrc : r ⬝ᵥ c = 0 := by
    rw [dotProduct_comm]
    simp [r, dotProduct_sub, dotProduct_add, dotProduct_smul, hc, hcu, hcv]
  have hru : r ⬝ᵥ u = 0 := by
    simp only [r, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
    rw [dotProduct_comm v u, huv]
    field_simp [huu.ne']
    ring
  have hrv : r ⬝ᵥ v = 0 := by
    simp only [r, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
    rw [huv]
    field_simp [hvv.ne']
    ring
  have hzero : det3 u v c • r = 0 := by
    rw [det3_smul_eq, hru, hrv, hrc]
    simp
  have hr0 : r = 0 := (smul_eq_zero.mp hzero).resolve_left hdet.ne'
  exact sub_eq_zero.mp hr0

/-- **3D Converse of Theorem 3D-Farkas (general `n_k ⬝ᵥ τ < A_k` form):**
For `c ≠ 0` and finitely many `n k` (`k : Fin m`) with `c ⬝ᵥ n k = 0` and `n k ≠ 0`,
if every positively spanning triple `(i, j, l)` (`w_i, w_j, w_l > 0`) has
`0 < w_i * A i + w_j * A j + w_l * A l` and every antiparallel pair `n i + λ • n j = 0`
(`0 < λ`) has `0 < A i + λ * A j`, then `∃ τ, c ⬝ᵥ τ = 0 ∧ ∀ k, n k ⬝ᵥ τ < A k`. -/
theorem farkas_3d_converse {m : ℕ} (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (n : Fin m → Fin 3 → ℝ) (A : Fin m → ℝ)
    (hn_orth : ∀ k : Fin m, c ⬝ᵥ n k = 0)
    (hn_ne : ∀ k : Fin m, n k ≠ 0)
    (htri : ∀ i j l : Fin m,
      0 < det3 (n j) (n l) c → 0 < det3 (n l) (n i) c → 0 < det3 (n i) (n j) c →
      0 < det3 (n j) (n l) c * A i + det3 (n l) (n i) c * A j + det3 (n i) (n j) c * A l)
    (hanti : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      0 < A i + lam * A j) :
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧ ∀ k : Fin m, n k ⬝ᵥ τ < A k := by
  obtain ⟨u, v, hcu, hcv, huv, huu, hvv, hdet_uvc⟩ := exists_perp_basis c hc
  have hexp : ∀ k : Fin m,
      n k = ((n k ⬝ᵥ u) / (u ⬝ᵥ u)) • u + ((n k ⬝ᵥ v) / (v ⬝ᵥ v)) • v :=
    fun k => perp_expand (hn_orth k) hcu hcv huv huu hvv hdet_uvc
  let p : Fin m → ℝ × ℝ := fun k => (n k ⬝ᵥ u, n k ⬝ᵥ v)
  have hp : ∀ k : Fin m, p k ≠ (0, 0) := by
    intro k hk
    have h1 : n k ⬝ᵥ u = 0 := congrArg Prod.fst hk
    have h2 : n k ⬝ᵥ v = 0 := congrArg Prod.snd hk
    apply hn_ne k
    rw [hexp k, h1, h2]
    simp
  have hanti2 : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → p i + lam • p j = (0, 0) →
      0 < A i + lam * A j := by
    intro i j lam hlam hsum
    have h1 : n i ⬝ᵥ u + lam * (n j ⬝ᵥ u) = 0 := by
      have := congrArg Prod.fst hsum; simpa [p] using this
    have h2 : n i ⬝ᵥ v + lam * (n j ⬝ᵥ v) = 0 := by
      have := congrArg Prod.snd hsum; simpa [p] using this
    have h3d : n i + lam • n j = 0 := by
      rw [hexp i, hexp j]
      ext q
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      have hu' : (n i ⬝ᵥ u / (u ⬝ᵥ u) + lam * (n j ⬝ᵥ u / (u ⬝ᵥ u))) = 0 := by
        field_simp [huu.ne']; linarith
      have hv' : (n i ⬝ᵥ v / (v ⬝ᵥ v) + lam * (n j ⬝ᵥ v / (v ⬝ᵥ v))) = 0 := by
        field_simp [hvv.ne']; linarith
      linear_combination u q * hu' + v q * hv'
    exact hanti i j lam hlam h3d
  have hdet_rel : ∀ a b : Fin m,
      det3 (n a) (n b) c = cross2 (p a) (p b) * (det3 u v c / ((u ⬝ᵥ u) * (v ⬝ᵥ v))) := by
    intro a b
    have ha := hexp a
    have hb := hexp b
    have hvu : det3 v u c = -det3 u v c := by simp [det3_eq]; ring
    have huu_c : det3 u u c = 0 := by simp [det3_eq]; ring
    have hvv_c : det3 v v c = 0 := by simp [det3_eq]; ring
    calc det3 (n a) (n b) c
        = det3 (((n a ⬝ᵥ u) / (u ⬝ᵥ u)) • u + ((n a ⬝ᵥ v) / (v ⬝ᵥ v)) • v)
               (((n b ⬝ᵥ u) / (u ⬝ᵥ u)) • u + ((n b ⬝ᵥ v) / (v ⬝ᵥ v)) • v) c := by
            conv_lhs => rw [ha, hb]
      _ = ((n a ⬝ᵥ u) / (u ⬝ᵥ u)) * ((n b ⬝ᵥ v) / (v ⬝ᵥ v)) * det3 u v c +
          ((n a ⬝ᵥ v) / (v ⬝ᵥ v)) * ((n b ⬝ᵥ u) / (u ⬝ᵥ u)) * det3 v u c := by
            simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
      _ = cross2 (p a) (p b) * (det3 u v c / ((u ⬝ᵥ u) * (v ⬝ᵥ v))) := by
            rw [hvu]; simp only [cross2, p]; field_simp [huu.ne', hvv.ne']; ring
  let K : ℝ := det3 u v c / ((u ⬝ᵥ u) * (v ⬝ᵥ v))
  have hK : 0 < K := div_pos hdet_uvc (mul_pos huu hvv)
  have htri2 : ∀ i j l : Fin m,
      0 < cross2 (p j) (p l) → 0 < cross2 (p l) (p i) → 0 < cross2 (p i) (p j) →
      0 < cross2 (p j) (p l) * A i + cross2 (p l) (p i) * A j + cross2 (p i) (p j) * A l := by
    intro i j l h1 h2 h3
    have hd1 : 0 < det3 (n j) (n l) c := by rw [hdet_rel j l]; exact mul_pos h1 hK
    have hd2 : 0 < det3 (n l) (n i) c := by rw [hdet_rel l i]; exact mul_pos h2 hK
    have hd3 : 0 < det3 (n i) (n j) c := by rw [hdet_rel i j]; exact mul_pos h3 hK
    have hpos := htri i j l hd1 hd2 hd3
    rw [hdet_rel j l, hdet_rel l i, hdet_rel i j] at hpos
    have : (cross2 (p j) (p l) * K) * A i + (cross2 (p l) (p i) * K) * A j +
        (cross2 (p i) (p j) * K) * A l =
        K * (cross2 (p j) (p l) * A i + cross2 (p l) (p i) * A j + cross2 (p i) (p j) * A l) := by
      ring
    rw [this] at hpos
    exact (mul_pos_iff_of_pos_left hK).mp hpos
  obtain ⟨x, y, hxy⟩ := farkas_2d_converse p A hp hanti2 htri2
  refine ⟨x • u + y • v, ?_, ?_⟩
  · simp [dotProduct_add, dotProduct_smul, hcu, hcv]
  · intro k
    have hdot : n k ⬝ᵥ (x • u + y • v) = (p k).1 * x + (p k).2 * y := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, p]
      ring
    rw [hdot]
    exact hxy k

/-- **Exact converse of `Farkas3D.feasible_implies_farkas` in `row3D` form:** -/
theorem farkas_3d_row_converse {m : ℕ} (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (n x_p : Fin m → Fin 3 → ℝ) (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hn_orth : ∀ k : Fin m, c ⬝ᵥ n k = 0)
    (hn_ne : ∀ k : Fin m, n k ≠ 0)
    (htri : ∀ i j l : Fin m,
      0 < det3 (n j) (n l) c → 0 < det3 (n l) (n i) c → 0 < det3 (n i) (n j) c →
      0 < det3 (n j) (n l) c * rotRHS σ G (x_p i) (n i) +
          det3 (n l) (n i) c * rotRHS σ G (x_p j) (n j) +
          det3 (n i) (n j) c * rotRHS σ G (x_p l) (n l))
    (hanti : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      0 < rotRHS σ G (x_p i) (n i) + lam * rotRHS σ G (x_p j) (n j)) :
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧ ∀ k : Fin m, row3D σ G (x_p k) (n k) τ < 0 := by
  obtain ⟨τ, hcτ, hlt⟩ :=
    farkas_3d_converse c hc n (fun k => rotRHS σ G (x_p k) (n k)) hn_orth hn_ne htri hanti
  refine ⟨τ, hcτ, fun k => ?_⟩
  rw [row3D_eq_sub_rotRHS]
  linarith [hlt k]

/-! ### 5. Pointwise plane-normal leaf -/

/-- **Pointwise Plane-Normal Leaf:**
Given a finite rim `n : Fin m → (Fin 3 → ℝ)` orthogonal to `c ≠ 0` (`n k ≠ 0`) with
endpoints `x_minus, x_plus : Fin m → (Fin 3 → ℝ)` and spin `σ_L` (e.g. `sigmaL` of `PlaneNormalSpin`),
if `0 < σ_L ⬝ᵥ w_T` for every positively spanning triple's 2-term torque vector and every
antiparallel pair's torque vector across endpoint choices, then there exists `τ ∈ c^⊥`
making all `2m` rim rows `row3D σ_L G (x_minus k) (n k) τ < 0` and `row3D σ_L G (x_plus k) (n k) τ < 0`
strictly negative! -/
theorem pointwise_planeNormal_leaf {m : ℕ} (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (n x_minus x_plus : Fin m → Fin 3 → ℝ) (σ_L : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hn_orth : ∀ k : Fin m, c ⬝ᵥ n k = 0)
    (hn_ne : ∀ k : Fin m, n k ≠ 0)
    (htri_torq : ∀ i j l : Fin m,
      0 < det3 (n j) (n l) c → 0 < det3 (n l) (n i) c → 0 < det3 (n i) (n j) c →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      ∀ pl ∈ ({x_minus l, x_plus l} : Set (Fin 3 → ℝ)),
      0 < σ_L ⬝ᵥ (det3 (n j) (n l) c • cross3 (G *ᵥ (pi - pl)) (n i) +
                  det3 (n l) (n i) c • cross3 (G *ᵥ (pj - pl)) (n j)))
    (hanti_torq : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      0 < σ_L ⬝ᵥ cross3 (n i) (G *ᵥ (pj - pi))) :
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧
      ∀ k : Fin m, row3D σ_L G (x_minus k) (n k) τ < 0 ∧
                   row3D σ_L G (x_plus k) (n k) τ < 0 := by
  let A : Fin m → ℝ := fun k => min (rotRHS σ_L G (x_minus k) (n k)) (rotRHS σ_L G (x_plus k) (n k))
  have hswap_neg : ∀ u v : Fin 3 → ℝ, -(cross3 σ_L u ⬝ᵥ v) = σ_L ⬝ᵥ cross3 v u := by
    intro u v
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    ring
  have hswap_pos : ∀ u v : Fin 3 → ℝ, cross3 σ_L u ⬝ᵥ v = σ_L ⬝ᵥ cross3 u v := by
    intro u v
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    ring
  let pick (k : Fin m) : Fin 3 → ℝ :=
    if rotRHS σ_L G (x_minus k) (n k) ≤ rotRHS σ_L G (x_plus k) (n k)
    then x_minus k else x_plus k
  have hpick_mem : ∀ k : Fin m, pick k ∈ ({x_minus k, x_plus k} : Set (Fin 3 → ℝ)) := by
    intro k
    dsimp only [pick]
    split_ifs <;> simp
  have hpick_eq : ∀ k : Fin m, A k = rotRHS σ_L G (pick k) (n k) := by
    intro k
    dsimp only [A, pick]
    split_ifs with h
    · exact min_eq_left h
    · exact min_eq_right (le_of_not_ge h)
  have htriA : ∀ i j l : Fin m,
      0 < det3 (n j) (n l) c → 0 < det3 (n l) (n i) c → 0 < det3 (n i) (n j) c →
      0 < det3 (n j) (n l) c * A i + det3 (n l) (n i) c * A j + det3 (n i) (n j) c * A l := by
    intro i j l h1 h2 h3
    rw [hpick_eq i, hpick_eq j, hpick_eq l]
    have hf := farkas_two_term c (n i) (n j) (n l) (hn_orth i) (hn_orth j) (hn_orth l)
      σ_L G (pick i) (pick j) (pick l)
    dsimp only at hf
    rw [hf]
    have hrhs : -det3 (n j) (n l) c * (cross3 σ_L (n i) ⬝ᵥ G *ᵥ (pick i - pick l)) -
        det3 (n l) (n i) c * (cross3 σ_L (n j) ⬝ᵥ G *ᵥ (pick j - pick l)) =
        σ_L ⬝ᵥ (det3 (n j) (n l) c • cross3 (G *ᵥ (pick i - pick l)) (n i) +
                det3 (n l) (n i) c • cross3 (G *ᵥ (pick j - pick l)) (n j)) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hswap_neg]
      ring
    rw [hrhs]
    exact htri_torq i j l h1 h2 h3 (pick i) (hpick_mem i) (pick j) (hpick_mem j) (pick l) (hpick_mem l)
  have hantiA : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      0 < A i + lam * A j := by
    intro i j lam hlam hanti
    rw [hpick_eq i, hpick_eq j,
      farkas_antiparallel (n i) (n j) lam hanti σ_L G (pick i) (pick j), hswap_pos]
    exact hanti_torq i j lam hlam hanti (pick i) (hpick_mem i) (pick j) (hpick_mem j)
  obtain ⟨τ, hcτ, hlt⟩ := farkas_3d_converse c hc n A hn_orth hn_ne htriA hantiA
  refine ⟨τ, hcτ, fun k => ⟨?_, ?_⟩⟩
  · have hk := hlt k
    have hmin : A k ≤ rotRHS σ_L G (x_minus k) (n k) := min_le_left _ _
    rw [row3D_eq_sub_rotRHS]
    linarith
  · have hk := hlt k
    have hmin : A k ≤ rotRHS σ_L G (x_plus k) (n k) := min_le_right _ _
    rw [row3D_eq_sub_rotRHS]
    linarith

/-! ### 6. Satisfiability examples -/

/-- Satisfiability example 1: the 4-normal square from `Farkas3D.counterexample_converse_without_antiparallel`
now with `A = ![1, 1, 1, 1]`, satisfying both hypotheses of `farkas_3d_converse` and yielding `τ`. -/
example :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    let n : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]
    let A : Fin 4 → ℝ := ![1, 1, 1, 1]
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧ ∀ k : Fin 4, n k ⬝ᵥ τ < A k := by
  dsimp only
  apply farkas_3d_converse ![0, 0, 1] (by intro h; have := congrFun h 2; norm_num at this)
    ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]] ![1, 1, 1, 1]
  · intro k; fin_cases k <;> simp [dotProduct_fin3]
  · intro k h; fin_cases k <;> [ (have := congrFun h 0; norm_num at this);
      (have := congrFun h 1; norm_num at this);
      (have := congrFun h 0; norm_num at this);
      (have := congrFun h 1; norm_num at this) ]
  · intro i j l h1 h2 h3
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [det3_eq] at h1 h2 h3 <;> linarith
  · intro i j lam hlam hanti
    have hi1 : ∀ k : Fin 4, ![1, 1, 1, 1] k = (1 : ℝ) := fun k => by fin_cases k <;> rfl
    rw [hi1 i, hi1 j]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hanti
    all_goals
      try (have h0 := congrFun hanti 0; simp at h0; linarith)
      try (have h1 := congrFun hanti 1; simp at h1; linarith)

/-- Satisfiability example 2: 5-gon normals in `c^⊥` (`c = ![0, 0, 1]`) with `A = ![1,1,1,1,1]`,
all positively spanning triples positive (and no antiparallel pairs), yielding `τ`. -/
example :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    let n : Fin 5 → Fin 3 → ℝ :=
      ![![1, 0, 0], ![1, 1, 0], ![-1, 2, 0], ![-1, -1, 0], ![1, -2, 0]]
    let A : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    ∃ τ : Fin 3 → ℝ, c ⬝ᵥ τ = 0 ∧ ∀ k : Fin 5, n k ⬝ᵥ τ < A k := by
  dsimp only
  apply farkas_3d_converse ![0, 0, 1] (by intro h; have := congrFun h 2; norm_num at this)
    ![![1, 0, 0], ![1, 1, 0], ![-1, 2, 0], ![-1, -1, 0], ![1, -2, 0]] ![1, 1, 1, 1, 1]
  · intro k; fin_cases k <;> simp [dotProduct_fin3]
  · intro k h; fin_cases k <;> [ (have := congrFun h 0; norm_num at this);
      (have := congrFun h 0; norm_num at this);
      (have := congrFun h 0; norm_num at this);
      (have := congrFun h 0; norm_num at this);
      (have := congrFun h 0; norm_num at this) ]
  · intro i j l h1 h2 h3
    have hi : ![1, 1, 1, 1, 1] i = (1 : ℝ) := by fin_cases i <;> rfl
    have hj : ![1, 1, 1, 1, 1] j = (1 : ℝ) := by fin_cases j <;> rfl
    have hl : ![1, 1, 1, 1, 1] l = (1 : ℝ) := by fin_cases l <;> rfl
    rw [hi, hj, hl]
    linarith
  · intro i j lam hlam hanti
    have hi : ![1, 1, 1, 1, 1] i = (1 : ℝ) := by fin_cases i <;> rfl
    have hj : ![1, 1, 1, 1, 1] j = (1 : ℝ) := by fin_cases j <;> rfl
    rw [hi, hj]
    linarith

end Minimality.Farkas3DConverse

#print axioms Minimality.Farkas3DConverse.exists_tau_of_strict_halfplane
#print axioms Minimality.Farkas3DConverse.exists_y_1d
#print axioms Minimality.Farkas3DConverse.farkas_2d_converse
#print axioms Minimality.Farkas3DConverse.farkas_3d_converse
#print axioms Minimality.Farkas3DConverse.farkas_3d_row_converse
#print axioms Minimality.Farkas3DConverse.pointwise_planeNormal_leaf
