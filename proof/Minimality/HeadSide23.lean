module

public import Minimality.ChordVolume
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# HT133: Head-Side Projection Identities (Carbon A202)

Plain `Fin 3 → ℝ` coordinate identities for the head-side `(2, 3)` projection along
`c := Y 3 - Y 2` in the normalized frame `Y 1 = 0, Y 0 = e₀, Y 2 = e₁, Y 6 = e₂`:
1. `D = det3 (Y 2 - Y 0) (Y 6 - Y 0) c = a3 + b3 + c3 - 1` and
   `det3 (Y 1 - Y 0) (Y 6 - Y 0) c = b3 - 1`.
2. `(HG1-EXACT)`: `hg1 = b4 * (a3 + c3) - (a4 + c4 - 1) * (b3 - 1)`.
3. `(BARY)`: `D • (Y 4 - Y 0) = hg1 • (Y 2 - Y 0) + l6 • (Y 6 - Y 0) + mu • c`,
   `l6 = t * det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0)`, and
   `D - hg1 - l6 = det3 (Y 3 - Y 2) (Y 6 - Y 2) (Y 4 - Y 2)`.
4. `(D1)`, `(D2)`, `(D3)`: note the exact signs in `(D1)` and `(D2)` are
   `z1 - z2 = (1 - b3) * G 1 1 - a3 * G 0 1 - c3 * G 1 2` and
   `a3 * (z0 - z1) + c3 * (z6 - z1) = w ⬝ᵥ (G *ᵥ w) - (1 - b3) * (a3 * G 0 1 + c3 * G 1 2)`.
   Thus the positivity corollary requires `G 0 1 ≤ 0` and `G 1 2 ≤ 0` (we include both
   the true corollary and explicit PD counterexamples when `G 0 1 ≥ 0`).
-/

namespace Minimality.HeadSide23

open Matrix
open Minimality.Farkas3D

/-! ### 1 & 2. `D`, `det3 (Y 1 - Y 0) (Y 6 - Y 0) c`, and `(HG1-EXACT)` -/

theorem headSide_dets (a3 b3 c3 a4 b4 c4 : ℝ) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y1 : Fin 3 → ℝ := ![0, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![a3, b3, c3]
    let y4 : Fin 3 → ℝ := ![a4, b4, c4]
    let c : Fin 3 → ℝ := y3 - y2
    Farkas3D.det3 (y2 - y0) (y6 - y0) c = a3 + b3 + c3 - 1 ∧
    Farkas3D.det3 (y1 - y0) (y6 - y0) c = b3 - 1 ∧
    Farkas3D.det3 (y4 - y0) (y6 - y0) c = b4 * (a3 + c3) - (a4 + c4 - 1) * (b3 - 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Farkas3D.det3_eq] <;> ring

/-! ### 3. `(BARY)` Projected Barycentric Identity Along `c = Y 3 - Y 2` -/

theorem bary_proj (Y : Fin 7 → (Fin 3 → ℝ)) {s t : ℝ}
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) :
    let c := Y 3 - Y 2
    let hg1 := Farkas3D.det3 (Y 4 - Y 0) (Y 6 - Y 0) c
    let D := Farkas3D.det3 (Y 2 - Y 0) (Y 6 - Y 0) c
    let l6 := Farkas3D.det3 (Y 2 - Y 0) (Y 4 - Y 0) c
    let mu := Farkas3D.det3 (Y 2 - Y 0) (Y 6 - Y 0) (Y 4 - Y 0)
    D • (Y 4 - Y 0) = hg1 • (Y 2 - Y 0) + l6 • (Y 6 - Y 0) + mu • c ∧
    l6 = t * Farkas3D.det3 (Y 4 - Y 0) (Y 5 - Y 0) (Y 2 - Y 0) ∧
    D - hg1 - l6 = Farkas3D.det3 (Y 3 - Y 2) (Y 6 - Y 2) (Y 4 - Y 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext k
    fin_cases k <;>
      simp [Farkas3D.det3_eq] <;>
      ring
  · have h3 : ∀ k : Fin 3,
        Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
      intro k
      have hk := congrFun hcopl k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk
      linarith
    simp only [Farkas3D.det3_eq, Pi.sub_apply, h3 0, h3 1, h3 2]
    ring
  · simp only [Farkas3D.det3_eq, Pi.sub_apply]
    ring

/-! ### 4. `(D1)`, `(D2)`, `(D3)` and Sign Corollary / Counterexamples -/

theorem headSide_D1_D2_D3 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (a3 b3 c3 : ℝ) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y1 : Fin 3 → ℝ := ![0, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![a3, b3, c3]
    let c : Fin 3 → ℝ := y3 - y2
    let z := fun (y : Fin 3 → ℝ) => (y - y1) ⬝ᵥ (G *ᵥ c)
    let w : Fin 3 → ℝ := a3 • y0 + c3 • y6
    (z y1 - z y2 = (1 - b3) * G 1 1 - a3 * G 0 1 - c3 * G 1 2) ∧
    (z y3 - z y2 = c ⬝ᵥ (G *ᵥ c)) ∧
    (a3 * (z y0 - z y1) + c3 * (z y6 - z y1) =
      w ⬝ᵥ (G *ᵥ w) - (1 - b3) * (a3 * G 0 1 + c3 * G 1 2)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hG10, hG21]; ring
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hG10, hG20, hG21]; ring

/-- Corrected corollary for `(D1)` and `(D2)`:
under `b3 < 1`, `0 < a3`, `0 < c3`, `G.PosDef`, and `G 0 1 ≤ 0`, `G 1 2 ≤ 0`,
we have `z y2 < z y1` and `0 < a3 * (z y0 - z y1) + c3 * (z y6 - z y1)`. -/
theorem headSide_pos_cor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    {a3 b3 c3 : ℝ} (hb3 : b3 < 1) (ha3 : 0 < a3) (hc3 : 0 < c3)
    (h01 : G 0 1 ≤ 0) (h12 : G 1 2 ≤ 0) :
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y1 : Fin 3 → ℝ := ![0, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![a3, b3, c3]
    let c : Fin 3 → ℝ := y3 - y2
    let z := fun (y : Fin 3 → ℝ) => (y - y1) ⬝ᵥ (G *ᵥ c)
    z y2 < z y1 ∧ 0 < a3 * (z y0 - z y1) + c3 * (z y6 - z y1) := by
  have hGsym : Gᵀ = G := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  obtain ⟨hd1, _, hd2⟩ := headSide_D1_D2_D3 hGsym a3 b3 c3
  dsimp only at hd1 hd2 ⊢
  have pos_of_ne : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v) := by
    intro v hv
    let x : Fin 3 →₀ ℝ := Finsupp.equivFunOnFinite.symm v
    have hx : x ≠ 0 := by
      intro h0; apply hv; ext i
      have := congrFun (congrArg DFunLike.coe h0) i
      simpa [x] using this
    have hs1 : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) = v ⬝ᵥ (G *ᵥ v) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have h1 : (∑ i : Fin 3, x.sum fun j xj => star (x i) * G i j * xj) =
          ∑ i : Fin 3, ∑ j : Fin 3, v i * G i j * v j := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp [x]
      rw [h1]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [← hs1]
    exact hG.2 hx
  have hG11 : 0 < G 1 1 := by
    have h := pos_of_ne ![0, 1, 0] (by intro h0; have := congrFun h0 1; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have hw_ne : a3 • (![1, 0, 0] : Fin 3 → ℝ) + c3 • ![0, 0, 1] ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
    linarith
  have hw_pos : 0 < (a3 • (![1, 0, 0] : Fin 3 → ℝ) + c3 • ![0, 0, 1]) ⬝ᵥ
      (G *ᵥ (a3 • ![1, 0, 0] + c3 • ![0, 0, 1])) :=
    pos_of_ne _ hw_ne
  refine ⟨?_, ?_⟩
  · have h1 : 0 < (1 - b3) * G 1 1 := mul_pos (sub_pos.mpr hb3) hG11
    have h2 : a3 * G 0 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3.le h01
    have h3 : c3 * G 1 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc3.le h12
    linarith
  · have h1 : a3 * G 0 1 + c3 * G 1 2 ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha3.le h01)
        (mul_nonpos_of_nonneg_of_nonpos hc3.le h12)
    have h2 : (1 - b3) * (a3 * G 0 1 + c3 * G 1 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hb3).le h1
    linarith

/-- Explicit rational satisfiability instance for `headSide_pos_cor` (`G = 1`, `a3 = 1, b3 = 1/2, c3 = 1`). -/
theorem headSide_satisfiable :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y1 : Fin 3 → ℝ := ![0, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![1, 1 / 2, 1]
    let c : Fin 3 → ℝ := y3 - y2
    let z := fun (y : Fin 3 → ℝ) => (y - y1) ⬝ᵥ (G *ᵥ c)
    G.PosDef ∧ z y2 < z y1 ∧ 0 < (1 : ℝ) * (z y0 - z y1) + (1 : ℝ) * (z y6 - z y1) := by
  have hG : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one
  have hcor := headSide_pos_cor hG (a3 := 1) (b3 := 1 / 2) (c3 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
  exact ⟨hG, hcor⟩

/-- Counterexamples showing that with `G 0 1 ≥ 0, G 1 2 ≥ 0` (instead of `≤ 0`),
neither `z y2 < z y1` nor `0 < a3 * (z y0 - z y1) + c3 * (z y6 - z y1)` holds in general:
1. `G₁ = !![100, 10, 0; 10, 2, 0; 0, 0, 1]` is `PosDef` with `G₁ 0 1 = 10 ≥ 0, G₁ 1 2 = 0`,
   `a3 = 1, b3 = 0, c3 = 1`, yet `z y1 - z y2 = -8 < 0`.
2. `G₂ = !![1, 5, 0; 5, 30, 0; 0, 0, 1]` is `PosDef` with `G₂ 0 1 = 5 ≥ 0, G₂ 1 2 = 0`,
   `a3 = 1, b3 = 0, c3 = 1`, yet `a3 * (z y0 - z y1) + c3 * (z y6 - z y1) = -3 < 0`. -/
theorem headSide_nonneg_offdiag_counterexamples :
    let G₁ : Matrix (Fin 3) (Fin 3) ℝ := !![100, 10, 0; 10, 2, 0; 0, 0, 1]
    let G₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 5, 0; 5, 30, 0; 0, 0, 1]
    let y0 : Fin 3 → ℝ := ![1, 0, 0]
    let y1 : Fin 3 → ℝ := ![0, 0, 0]
    let y2 : Fin 3 → ℝ := ![0, 1, 0]
    let y6 : Fin 3 → ℝ := ![0, 0, 1]
    let y3 : Fin 3 → ℝ := ![1, 0, 1]
    let c : Fin 3 → ℝ := y3 - y2
    G₁.PosDef ∧ G₁ 0 1 ≥ 0 ∧ G₁ 1 2 ≥ 0 ∧
      ((y1 - y1) ⬝ᵥ (G₁ *ᵥ c) - (y2 - y1) ⬝ᵥ (G₁ *ᵥ c) = -8) ∧
    G₂.PosDef ∧ G₂ 0 1 ≥ 0 ∧ G₂ 1 2 ≥ 0 ∧
      ((1 : ℝ) * ((y0 - y1) ⬝ᵥ (G₂ *ᵥ c) - (y1 - y1) ⬝ᵥ (G₂ *ᵥ c)) +
       (1 : ℝ) * ((y6 - y1) ⬝ᵥ (G₂ *ᵥ c) - (y1 - y1) ⬝ᵥ (G₂ *ᵥ c)) = -3) := by
  have hPD1 : (!![(100 : ℝ), 10, 0; 10, 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hq : (x.sum fun i xi => x.sum fun j xj =>
          star xi * (!![(100 : ℝ), 10, 0; 10, 2, 0; 0, 0, 1] i j) * xj) =
          (10 * x 0 + x 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        have h1 : (∑ i : Fin 3, x.sum fun j xj =>
            star (x i) * (!![(100 : ℝ), 10, 0; 10, 2, 0; 0, 0, 1] i j) * xj) =
            ∑ i : Fin 3, ∑ j : Fin 3,
              x i * (!![(100 : ℝ), 10, 0; 10, 2, 0; 0, 0, 1] i j) * x j := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [star_trivial]
        rw [h1]
        simp [Fin.sum_univ_three]; ring
      rw [hq]
      by_contra hle
      push Not at hle
      have hsq1 : (10 * x 0 + x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (10 * x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hsq2 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (10 * x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hsq3 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (10 * x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hsq2
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hsq3
      have hx0 : x 0 = 0 := by
        have h10 : 10 * x 0 + x 1 = 0 := sq_eq_zero_iff.mp hsq1
        linarith
      apply hx; ext i; fin_cases i <;> assumption
  have hPD2 : (!![(1 : ℝ), 5, 0; 5, 30, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hq : (x.sum fun i xi => x.sum fun j xj =>
          star xi * (!![(1 : ℝ), 5, 0; 5, 30, 0; 0, 0, 1] i j) * xj) =
          (x 0 + 5 * x 1) ^ 2 + 5 * x 1 ^ 2 + x 2 ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        have h1 : (∑ i : Fin 3, x.sum fun j xj =>
            star (x i) * (!![(1 : ℝ), 5, 0; 5, 30, 0; 0, 0, 1] i j) * xj) =
            ∑ i : Fin 3, ∑ j : Fin 3,
              x i * (!![(1 : ℝ), 5, 0; 5, 30, 0; 0, 0, 1] i j) * x j := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [star_trivial]
        rw [h1]
        simp [Fin.sum_univ_three]; ring
      rw [hq]
      by_contra hle
      push Not at hle
      have hsq1 : (x 0 + 5 * x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + 5 * x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hsq2 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + 5 * x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hsq3 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + 5 * x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hsq2
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hsq3
      have hx0 : x 0 = 0 := by
        have h05 : x 0 + 5 * x 1 = 0 := sq_eq_zero_iff.mp hsq1
        linarith
      apply hx; ext i; fin_cases i <;> assumption
  refine ⟨hPD1, by norm_num, by norm_num, ?_, hPD2, by norm_num, by norm_num, ?_⟩
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num

end Minimality.HeadSide23

#print axioms Minimality.HeadSide23.headSide_dets
#print axioms Minimality.HeadSide23.bary_proj
#print axioms Minimality.HeadSide23.headSide_D1_D2_D3
#print axioms Minimality.HeadSide23.headSide_pos_cor
#print axioms Minimality.HeadSide23.headSide_satisfiable
#print axioms Minimality.HeadSide23.headSide_nonneg_offdiag_counterexamples
