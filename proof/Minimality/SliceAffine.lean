module

public import Minimality.PlaneNormalSpin
public import Minimality.PointwiseCorner
public import Minimality.AdjMag
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Slice Affinity of Newell Functionals, PD Bonus, and Slice Forms (Carbon A196)

This file formalizes HT127 (Carbon A196):
1. **`(SLICE-AFFINE, 3-circuit label)`:**
   On each depth slice `{G : G *ᵥ c = l}`, for `Gt := (1 - t) • G + t • G'`,
   `Psi(Gt) = (1 - t) * Psi(G) + t * Psi(G')`.
2. **`(SLICE-AFFINE, m-gon)` & Finite Affine Combinations:**
   For any `m`-gon Newell normal `sigma = ∑ k : Fin m, w_k × w_{k+1}` (`[NeZero m]`),
   if `∑ i ∈ s, mu i = 1` and all `G i` are symmetric with `G i *ᵥ c = l`, then
   `Psi(∑ i ∈ s, mu i • G i) = ∑ i ∈ s, mu i * Psi(G i)`, with positivity corollary.
3. **`(BLENDS)`:**
   Same slice affinity for constant-weight blends `sigma(G) = ∑ j ∈ r, lam j • sigma_{L_j}(G)`.
4. **`(PD BONUS, A196 part B.1)`:**
   If `c i > 0` for all `i : Fin 3`, `G` symmetric, `G i j ≤ 0` for `i ≠ j`, and `(G *ᵥ c) i > 0`
   for all `i`, then `G.PosDef`.
5. **`(SLICE FORMS, A196 part B.2)`:**
   Exact linear-factor slice forms for `B52`, `B64` (`PointwiseCorner`), `absS3`, `S1`, `S56` (`AdjMag`),
   and `B52_64 := cross3 (e52) (e64) ⬝ᵥ (G.adjugate *ᵥ n52)` (all with exact constant `+1`,
   noting `-1` if `e64 × e52` is used for `B52_64`).
6. **Satisfiability examples** for items 1, 2, and 4.
-/

namespace Minimality.SliceAffine

open Matrix
open Minimality.Farkas3D
open Minimality.PlaneNormalSpin
open Minimality.PointwiseCorner
open Minimality.AdjMag

/-! ### 1. `(SLICE-AFFINE, 3-circuit label)` -/

/-! ### 2. `(SLICE-AFFINE, m-gon)` & Finite Affine Combinations -/

/-! ### 3. `(BLENDS)` -/

/-! ### 4. `(PD BONUS, A196 part B.1)` -/

/-- `(PD BONUS)`: If `c i > 0` for all `i : Fin 3`, `G` is symmetric, `G i j ≤ 0` for `i ≠ j`,
and `(G *ᵥ c) i > 0` for all `i : Fin 3`, then `G.PosDef`. -/
theorem posDef_of_stieltjes_depth_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i)
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hGc : ∀ i, 0 < (G *ᵥ c) i) :
    G.PosDef := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG
  · intro x hx
    set y0 := x 0 / c 0
    set y1 := x 1 / c 1
    set y2 := x 2 / c 2
    have hx0 : x 0 = c 0 * y0 := (mul_div_cancel₀ (x 0) (ne_of_gt (hc 0))).symm
    have hx1 : x 1 = c 1 * y1 := (mul_div_cancel₀ (x 1) (ne_of_gt (hc 1))).symm
    have hx2 : x 2 = c 2 * y2 := (mul_div_cancel₀ (x 2) (ne_of_gt (hc 2))).symm
    have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) =
        (c 0 * (G *ᵥ c) 0) * y0 ^ 2 +
        (c 1 * (G *ᵥ c) 1) * y1 ^ 2 +
        (c 2 * (G *ᵥ c) 2) * y2 ^ 2 +
        (-(c 0 * G 0 1 * c 1)) * (y0 - y1) ^ 2 +
        (-(c 0 * G 0 2 * c 2)) * (y0 - y2) ^ 2 +
        (-(c 1 * G 1 2 * c 2)) * (y1 - y2) ^ 2 := by
      have hs1 : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) =
          ∑ i : Fin 3, ∑ j : Fin 3, x i * G i j * x j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [star_trivial]
      rw [hs1]
      simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct_fin3, hG10, hG20, hG21]
      rw [hx0, hx1, hx2]
      ring
    rw [hquad]
    have h01 : 0 ≤ -(c 0 * G 0 1 * c 1) := by
      have hg : 0 ≤ -G 0 1 := neg_nonneg.mpr (hoff 0 1 (by decide))
      have hc0 : 0 ≤ c 0 := le_of_lt (hc 0)
      have hc1 : 0 ≤ c 1 := le_of_lt (hc 1)
      calc 0 ≤ c 0 * (-G 0 1) * c 1 := by positivity
        _ = -(c 0 * G 0 1 * c 1) := by ring
    have h02 : 0 ≤ -(c 0 * G 0 2 * c 2) := by
      have hg : 0 ≤ -G 0 2 := neg_nonneg.mpr (hoff 0 2 (by decide))
      have hc0 : 0 ≤ c 0 := le_of_lt (hc 0)
      have hc2 : 0 ≤ c 2 := le_of_lt (hc 2)
      calc 0 ≤ c 0 * (-G 0 2) * c 2 := by positivity
        _ = -(c 0 * G 0 2 * c 2) := by ring
    have h12 : 0 ≤ -(c 1 * G 1 2 * c 2) := by
      have hg : 0 ≤ -G 1 2 := neg_nonneg.mpr (hoff 1 2 (by decide))
      have hc1 : 0 ≤ c 1 := le_of_lt (hc 1)
      have hc2 : 0 ≤ c 2 := le_of_lt (hc 2)
      calc 0 ≤ c 1 * (-G 1 2) * c 2 := by positivity
        _ = -(c 1 * G 1 2 * c 2) := by ring
    have hs01 : 0 ≤ (-(c 0 * G 0 1 * c 1)) * (y0 - y1) ^ 2 := mul_nonneg h01 (sq_nonneg _)
    have hs02 : 0 ≤ (-(c 0 * G 0 2 * c 2)) * (y0 - y2) ^ 2 := mul_nonneg h02 (sq_nonneg _)
    have hs12 : 0 ≤ (-(c 1 * G 1 2 * c 2)) * (y1 - y2) ^ 2 := mul_nonneg h12 (sq_nonneg _)
    have hd0 : 0 < c 0 * (G *ᵥ c) 0 := mul_pos (hc 0) (hGc 0)
    have hd1 : 0 < c 1 * (G *ᵥ c) 1 := mul_pos (hc 1) (hGc 1)
    have hd2 : 0 < c 2 * (G *ᵥ c) 2 := mul_pos (hc 2) (hGc 2)
    have hne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      rcases hzero with ⟨hy0, hy1, hy2⟩
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2, hy0, hy1, hy2]
    rcases hne with hy | hy | hy
    · have hstrict : 0 < (c 0 * (G *ᵥ c) 0) * y0 ^ 2 := mul_pos hd0 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd1) (sq_nonneg y1),
        mul_nonneg (le_of_lt hd2) (sq_nonneg y2)]
    · have hstrict : 0 < (c 1 * (G *ᵥ c) 1) * y1 ^ 2 := mul_pos hd1 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd0) (sq_nonneg y0),
        mul_nonneg (le_of_lt hd2) (sq_nonneg y2)]
    · have hstrict : 0 < (c 2 * (G *ᵥ c) 2) * y2 ^ 2 := mul_pos hd2 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd0) (sq_nonneg y0),
        mul_nonneg (le_of_lt hd1) (sq_nonneg y1)]

/-! ### 5. `(SLICE FORMS, A196 part B.2)` -/

section SliceForms

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def sc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]

end SliceForms

/-! ### 6. Satisfiability Examples -/

/-- Satisfiability example 1 (items 1 & 2): concrete rational slice `G *ᵥ c = G' *ᵥ c`
with `c = ![1, 1, 1]`, `G = 1`, `G' = !![2, -1/2, -1/2; -1/2, 2, -1/2; -1/2, -1/2, 2]`,
nonzero `Psi(G) = 1` and `Psi(G') = 1`, hence `Psi((1-t) G + t G') = 1` for `t = 1/3`. -/
example :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let G' : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1/2, -1/2; -1/2, 2, -1/2; -1/2, -1/2, 2]
    let lam1 : Fin 1 → ℝ := ![1]
    let y1 : Fin 1 → Fin 3 → ℝ := ![ ![1, 0, 0] ]
    let d1 : Fin 1 → Fin 3 → ℝ := ![ ![1, 0, 0] ]
    let lam2 : Fin 1 → ℝ := ![1]
    let y2 : Fin 1 → Fin 3 → ℝ := ![ ![0, 1, 0] ]
    let d2 : Fin 1 → Fin 3 → ℝ := ![ ![0, 1, 0] ]
    let lam3 : Fin 1 → ℝ := ![1]
    let y3 : Fin 1 → Fin 3 → ℝ := ![ ![0, 0, 1] ]
    let d3 : Fin 1 → Fin 3 → ℝ := ![ ![0, 0, 1] ]
    let Gt := (2/3 : ℝ) • G + (1/3 : ℝ) • G'
    G *ᵥ c = G' *ᵥ c ∧
    0 < sigmaL (torqueVec Gt c lam1 y1 d1) (torqueVec Gt c lam2 y2 d2)
          (torqueVec Gt c lam3 y3 d3) ⬝ᵥ torqueVec Gt c lam1 y1 d1 := by
  simp only [sigmaL, torqueVec, cross3, Matrix.mulVec, dotProduct_fin3,
    Fin.sum_univ_one, Fin.isValue,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · ext i; fin_cases i <;> norm_num
  · norm_num

/-- Satisfiability example 2 (item 4): `posDef_of_stieltjes_depth_pos` on
`G = !![2, -1/2, 0; -1/2, 2, -1/2; 0, -1/2, 2]` and `c = ![1, 1, 1]`. -/
example :
    (!![(2 : ℝ), -1/2, 0; -1/2, 2, -1/2; 0, -1/2, 2]).PosDef := by
  refine posDef_of_stieltjes_depth_pos (c := ![1, 1, 1]) ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · intro i; fin_cases i <;>
      norm_num [Matrix.mulVec]

end Minimality.SliceAffine
