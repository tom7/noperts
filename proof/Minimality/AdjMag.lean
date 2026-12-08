import Minimality.Farkas3D
import Minimality.PlaneNormalSpin
import Minimality.PointwiseCorner
import Minimality.CellCert
import Minimality.LabelL1

/-!
# Carbon A193 Identities: Linear-Factor Structure of Adjugate-Lift Quadratics

This file formalizes HT125 (Carbon A193):
1. **Cauchy-Binet and `(ADJ-MAG)`:**
   Universal degree-2 identities for `(u × w)^T (adj G) (v × c)` and
   `c_k * ((u × w)^T (adj G) (v × c)) = ((e_k × n)^T G u)(w^T G c) - ((e_k × n)^T G w)(u^T G c)`.
2. **`(S3-POS)`, `(S1-Z0)`, `(S1-MAG)`:**
   Exact degree-2 two-term decompositions of `|S₃(G)|` and `S₁(G)` in the `LabelL1` frame.
3. **Group 4 (Edge-05) Circuits `(PSI-G4-2)`, `(PSI-G4-1)`, `(PSI-G4-3)` and `S₅₆`:**
   Exact closed forms of `G4_2 = (5, 6, 6)`, `G4_1 = (0, 5, 6)`, and `G4_3 = (4, 5, 6)`
   (noting the sign `x₄ - x₆` in `w_{G4_3} - w_{G4_2}`).
4. **5-gon `L2` Newell Decomposition:**
   `sigma_L2 = sigma_L1 + (w_T64 - w_C2) × (w_C2 - w_C1)` for any polygon `(w₁, w₂, w₃, w₄)`
   with inserted vertex `w_*`.
5. **`CellCert`-style Positivity Lemma:**
   If `Q = ∑ i ∈ s, l i * d i` with `l i ≥ 0`, `d i > 0`, and `∃ i₀ ∈ s, 0 < l i₀`, then `0 < Q`.
-/

namespace Minimality.AdjMag

open Matrix
open Minimality.Farkas3D
open Minimality.LabelL1

/-! ### 1. Cauchy-Binet and `(ADJ-MAG)` -/

/-- Universal 3D Cauchy-Binet identity for symmetric `G`:
`(u × w) ⬝ᵥ (G.adjugate *ᵥ (v × c)) = (u ⬝ᵥ (G *ᵥ v)) * (w ⬝ᵥ (G *ᵥ c)) - (w ⬝ᵥ (G *ᵥ v)) * (u ⬝ᵥ (G *ᵥ c))`. -/
theorem cauchy_binet_3d {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (u v w c : Fin 3 → ℝ) :
    cross3 u w ⬝ᵥ (G.adjugate *ᵥ cross3 v c) =
      (u ⬝ᵥ (G *ᵥ v)) * (w ⬝ᵥ (G *ᵥ c)) - (w ⬝ᵥ (G *ᵥ v)) * (u ⬝ᵥ (G *ᵥ c)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

/-- Universal `(ADJ-MAG)` identity: for any basis vector `e_k := Pi.single k 1` (`k : Fin 3`)
and `n := cross3 v c`,
`c k * ((u × w) ⬝ᵥ (G.adjugate *ᵥ (v × c))) = ((e_k × n) ⬝ᵥ (G *ᵥ u)) * (w ⬝ᵥ (G *ᵥ c)) - ((e_k × n) ⬝ᵥ (G *ᵥ w)) * (u ⬝ᵥ (G *ᵥ c))`. -/
theorem adj_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (k : Fin 3) (u v w c : Fin 3 → ℝ) :
    c k * (cross3 u w ⬝ᵥ (G.adjugate *ᵥ cross3 v c)) =
      (cross3 (Pi.single k (1 : ℝ)) (cross3 v c) ⬝ᵥ (G *ᵥ u)) * (w ⬝ᵥ (G *ᵥ c)) -
      (cross3 (Pi.single k (1 : ℝ)) (cross3 v c) ⬝ᵥ (G *ᵥ w)) * (u ⬝ᵥ (G *ᵥ c)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  rw [cauchy_binet_3d hG u v w c]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true,
      dotProduct_fin3, Matrix.mulVec,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    rw [hG10, hG20, hG21] <;>
    ring

/-! ### 2. `(S3-POS)`, `(S1-Z0)`, `(S1-MAG)` in the `LabelL1` Frame -/

section FrameL1

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

private def ax0 : Fin 3 → ℝ := ![1, 0, 0]
private def ax2 : Fin 3 → ℝ := ![0, 1, 0]
private def ax6 : Fin 3 → ℝ := ![0, 0, 1]
private def ac : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def ax4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def ax5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def ae52 : Fin 3 → ℝ := ax2 - ax5 a₅ b₅ c₅
private def ae26 : Fin 3 → ℝ := ax6 - ax2
private def ae64 : Fin 3 → ℝ := ax4 a₄ b₄ c₄ - ax6
private def ae40 : Fin 3 → ℝ := ax0 - ax4 a₄ b₄ c₄
private def ae05 : Fin 3 → ℝ := ax5 a₅ b₅ c₅ - ax0

private def an52 : Fin 3 → ℝ := cross3 (ae52 a₅ b₅ c₅) (ac a₃ b₃ c₃)
private def an26 : Fin 3 → ℝ := cross3 ae26 (ac a₃ b₃ c₃)
private def an64 : Fin 3 → ℝ := cross3 (ae64 a₄ b₄ c₄) (ac a₃ b₃ c₃)
private def an40 : Fin 3 → ℝ := cross3 (ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃)
private def an05 : Fin 3 → ℝ := cross3 (ae05 a₅ b₅ c₅) (ac a₃ b₃ c₃)

private def az (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃)

private def aN046 : Fin 3 → ℝ := cross3 (ae40 a₄ b₄ c₄) (ax0 - ax6)

/-- `|S₃(G)| = N₀₄₆ᵀ (adj G) n₄₀`. -/
def absS3 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  aN046 a₄ b₄ c₄ ⬝ᵥ (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄)

/-- `S₁(G) = (1, 1, 1)ᵀ (adj G) (-n₄₀)`. -/
def S1 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ![(1 : ℝ), 1, 1] ⬝ᵥ (G.adjugate *ᵥ (-an40 a₃ b₃ c₃ a₄ b₄ c₄))

/-- `(S3-POS)`:
`|S₃(G)| = (e₄₀ᵀ G e₄₀) * (z₀ - z₆) + ((x₀ - x₆)ᵀ G e₄₀) * (z₄ - z₀)`. -/
theorem a193_s3_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    absS3 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (ae40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) +
      ((ax0 - ax6) ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax0) := by
  have hcb := cauchy_binet_3d hG
    (ae40 a₄ b₄ c₄) (ae40 a₄ b₄ c₄) (ax0 - ax6) (ac a₃ b₃ c₃)
  have hL : absS3 a₃ b₃ c₃ a₄ b₄ c₄ G =
      cross3 (ae40 a₄ b₄ c₄) (ax0 - ax6) ⬝ᵥ
        (G.adjugate *ᵥ cross3 (ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃)) := rfl
  have hz06 : (ax0 - ax6) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6 := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  have hz40 : ae40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      -(az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax0) := by
    simp only [az, ae40, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hL, hcb, hz06, hz40]
  ring

/-- `(S1-Z0)`:
`S₁(G) = ((x₀ - x₆)ᵀ G e₄₀) * (z₀ - z₂) - ((x₀ - x₂)ᵀ G e₄₀) * (z₀ - z₆)`. -/
theorem a193_s1_z0 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
      ((ax0 - ax6) ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax2) -
      ((ax0 - ax2) ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hcb := cauchy_binet_3d hG
    (ax2 - ax0) (-ae40 a₄ b₄ c₄) (ax6 - ax0) (ac a₃ b₃ c₃)
  have h111 : cross3 (ax2 - ax0) (ax6 - ax0) = ![(1 : ℝ), 1, 1] := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [ax0, ax2, ax6, Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hneg_n40 : cross3 (-ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃) = -an40 a₃ b₃ c₃ a₄ b₄ c₄ := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [an40, Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
      ring
  have hS1 : S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
      cross3 (ax2 - ax0) (ax6 - ax0) ⬝ᵥ
        (G.adjugate *ᵥ cross3 (-ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃)) := by
    rw [h111, hneg_n40]; rfl
  rw [hS1, hcb]
  simp only [az, ae40, ax0, ax2, ax6, ax4, ac,
    dotProduct_fin3, Matrix.mulVec, Pi.sub_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

/-- `(S1-MAG)`:
`a₃ * S₁(G) = (-(e₁ × n₄₀)ᵀ G e₂₆) * (z₀ - z₆) + ((e₁ × n₄₀)ᵀ G (x₀ - x₆)) * (z₆ - z₂)`. -/
theorem a193_s1_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    a₃ * S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (-(cross3 (Pi.single 0 (1 : ℝ)) (an40 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ ae26))) *
        (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) +
      (cross3 (Pi.single 0 (1 : ℝ)) (an40 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ (ax0 - ax6))) *
        (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) := by
  have hadj := adj_mag hG 0 (ax0 - ax6) (ae40 a₄ b₄ c₄) ae26 (ac a₃ b₃ c₃)
  have h111 : cross3 (ax0 - ax6) ae26 = -![(1 : ℝ), 1, 1] := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [ae26, ax0, ax2, ax6, Pi.sub_apply, Pi.neg_apply,
        cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hS1 : S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
      cross3 (ax0 - ax6) ae26 ⬝ᵥ (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄) := by
    rw [h111]
    simp only [S1, dotProduct_fin3, Matrix.mulVec, Pi.neg_apply]
    ring
  have hc0 : ac a₃ b₃ c₃ 0 = a₃ := rfl
  have hn40 : cross3 (ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃) = an40 a₃ b₃ c₃ a₄ b₄ c₄ := rfl
  have hz62 : ae26 ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) = az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2 := by
    simp only [az, ae26, dotProduct_fin3, Pi.sub_apply]; ring
  have hz06 : (ax0 - ax6) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6 := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hc0, hn40, hz62, hz06] at hadj
  rw [hS1, hadj]
  ring

/-! ### 3. Group 4 (Edge-05) Circuits `(PSI-G4-2)`, `(PSI-G4-1)`, `(PSI-G4-3)` and `S₅₆` -/

private def adet2 (u v : Fin 3 → ℝ) : ℝ := u 1 * v 2 - u 2 * v 1

/-- `w₄₅ := det2_12 n₄₀ n₀₅ = (u₁ v₄ - u₄ v₁) / beta`. -/
def lw45 : ℝ := adet2 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (an05 a₃ b₃ c₃ a₅ b₅ c₅)

/-- `(3D-05B)`: `u₁ • n₀₅ = w₄₅ • n₅₂ + v₁ • n₄₀` (identically) and
`beta * w₄₅ = u₁ * v₄ - u₄ * v₁`. -/
theorem a193_3d_05b :
    (lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • an05 a₃ b₃ c₃ a₅ b₅ c₅ =
      lw45 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ • an52 a₃ b₃ c₃ a₅ b₅ c₅ +
      lv1 a₃ b₃ c₃ a₅ b₅ c₅ • an40 a₃ b₃ c₃ a₄ b₄ c₄) ∧
    (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lw45 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ -
      lu4 a₃ b₃ c₃ a₄ b₄ c₄ * lv1 a₃ b₃ c₃ a₅ b₅ c₅) := by
  have hlu1 : lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      adet2 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (an52 a₃ b₃ c₃ a₅ b₅ c₅) := rfl
  have hlv1 : lv1 a₃ b₃ c₃ a₅ b₅ c₅ =
      adet2 (an05 a₃ b₃ c₃ a₅ b₅ c₅) (an52 a₃ b₃ c₃ a₅ b₅ c₅) := rfl
  have hlbeta : lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      adet2 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (an52 a₃ b₃ c₃ a₅ b₅ c₅) := rfl
  have hlv4 : lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      adet2 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (an05 a₃ b₃ c₃ a₅ b₅ c₅) := rfl
  have hlu4 : lu4 a₃ b₃ c₃ a₄ b₄ c₄ =
      adet2 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (an40 a₃ b₃ c₃ a₄ b₄ c₄) := rfl
  rw [hlu1, hlv1, hlbeta, hlv4, hlu4]
  refine ⟨?_, ?_⟩
  · ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [lw45, adet2, an05, an52, an40, ae05, ae52, ae40, ac,
        ax0, ax2, ax4, ax5, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cross3_apply_0, cross3_apply_1, cross3_apply_2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  · simp only [lw45, adet2, an64, an40, an05, an52, ae64, ae40, ae05, ae52, ac,
      ax0, ax2, ax4, ax5, ax6, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- `S₅₆(G) := ((x₆ - x₅) × (x₀ - x₆))ᵀ (adj G) n₄₀`. -/
def S56 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 (ax6 - ax5 a₅ b₅ c₅) (ax0 - ax6) ⬝ᵥ (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄)

/-- `S₅₆` two-term linear-factor identity:
`S₅₆(G) = ((x₆ - x₅)ᵀ G e₄₀) * (z₀ - z₆) + ((x₀ - x₆)ᵀ G e₄₀) * (z₅ - z₆)`. -/
theorem a193_s56_eq {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      ((ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) +
      ((ax0 - ax6) ⬝ᵥ (G *ᵥ ae40 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax6) := by
  have hcb := cauchy_binet_3d hG
    (ax6 - ax5 a₅ b₅ c₅) (ae40 a₄ b₄ c₄) (ax0 - ax6) (ac a₃ b₃ c₃)
  have hS : S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      cross3 (ax6 - ax5 a₅ b₅ c₅) (ax0 - ax6) ⬝ᵥ
        (G.adjugate *ᵥ cross3 (ae40 a₄ b₄ c₄) (ac a₃ b₃ c₃)) := rfl
  have hz06 : (ax0 - ax6) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6 := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  have hz56 : (ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      -(az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax6) := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hS, hcb, hz06, hz56]
  ring

/-- `(PSI-G4-2)` (cleared of `a₃ * u₁` and `alpha'`):
`u₁ * (sigmaL1_scaled ⬝ᵥ (n₀₅ × G (x₆ - x₅))) * a₃`
`= u₁ * gamma * ((beta * w₄₅ * (z₀ - z₆) + v₁ * u₄ * (z₅ - z₆)) * B₅₂ + (beta * v₁) * (z₅ - z₂) * S₅₆)`. -/
theorem a193_psi_g4_2 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
        cross3 (an05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅))) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅ *
        ((lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lw45 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
            (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) +
          lv1 a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
            (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax6)) *
          lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
         (lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lv1 a₃ b₃ c₃ a₅ b₅ c₅) *
          (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) *
          S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) := by
  have h05 := (a193_3d_05b a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅).1
  have h05_0 := congrFun h05 0; have h05_1 := congrFun h05 1; have h05_2 := congrFun h05 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h05_0 h05_1 h05_2
  have hsplit : lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
      (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
        cross3 (an05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅))) * a₃ =
      lw45 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
          cross3 (an52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) * a₃) +
      lv1 a₃ b₃ c₃ a₅ b₅ c₅ *
        (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
          cross3 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) * a₃) := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    linear_combination
      (a₃ * (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 0 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 2 -
        sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 2 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 0)) * h05_1 +
      (a₃ * (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 1 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 0 -
        sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 0 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 1)) * h05_2 +
      (a₃ * (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 2 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 1 -
        sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G 1 * (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) 2)) * h05_0
  have hblk52 : sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (an52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        lgamma a₃ b₃ c₃ a₅ b₅ c₅ * (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) *
        (cross3 (ae52 a₅ b₅ c₅) (ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ
          (G.adjugate *ᵥ an52 a₃ b₃ c₃ a₅ b₅ c₅)) :=
    a191_blk52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (ax6 - ax5 a₅ b₅ c₅)
  have hblk40 : sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
          (-((ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃))) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
         lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
          (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) *
          (cross3 (ax6 - ax5 a₅ b₅ c₅) (ax0 - ax6) ⬝ᵥ
            (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄))) :=
    a191_blk40 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (ax6 - ax5 a₅ b₅ c₅)
  have hB52 : cross3 (ae52 a₅ b₅ c₅) (ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ
      (G.adjugate *ᵥ an52 a₃ b₃ c₃ a₅ b₅ c₅) = lB52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    have hlB52 : lB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
        (ae52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
          (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) +
        ((ax6 - ax2) ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
          (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) := rfl
    rw [hlB52]
    simp only [az, ae52, an52, ac, ax2, ax5, ax6,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]; ring
  have hz56 : -((ax6 - ax5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃)) =
      az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax6 := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  have hS56 : cross3 (ax6 - ax5 a₅ b₅ c₅) (ax0 - ax6) ⬝ᵥ
      (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄) = S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G := rfl
  rw [hB52] at hblk52
  rw [hz56, hS56] at hblk40
  rw [hsplit, hblk52, hblk40]
  ring

/-- `(PSI-G4-1)` (in `sigmaL1_scaled` form, cleared of `a₃`):
with `w_{G4_1} = alpha''' (n₀₅ × G(x₆ - x₅)) + gamma''' (n₄₀ × G(x₆ - x₀))`,
the `n₄₀ × G(x₆ - x₀)` term evaluates cleanly to `u₁ * gamma * u₄ * (z₀ - z₆) * B₅₂`. -/
theorem a193_psi_g4_1 (alpha''' gamma''' : ℝ)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      (alpha''' • cross3 (an05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅)) +
       gamma''' • cross3 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax6 - ax0)))) * a₃ =
      alpha''' * (sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
        cross3 (an05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (ax6 - ax5 a₅ b₅ c₅))) * a₃ +
      gamma''' * lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * lgamma a₃ b₃ c₃ a₅ b₅ c₅ *
        lu4 a₃ b₃ c₃ a₄ b₄ c₄ * (az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6) *
        lB52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
  have hblk40 : sigmaL1_scaled a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G ⬝ᵥ
      cross3 (an40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax6 - ax0)) * a₃ =
      lu1 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lu4 a₃ b₃ c₃ a₄ b₄ c₄ *
          (-((ax6 - ax0) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃))) * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G +
         lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lbeta a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
          (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) *
          (cross3 (ax6 - ax0) (ax0 - ax6) ⬝ᵥ
            (G.adjugate *ᵥ an40 a₃ b₃ c₃ a₄ b₄ c₄))) :=
    a191_blk40 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG (ax6 - ax0)
  have hzero : cross3 (ax6 - ax0) (ax0 - ax6) = 0 := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [Pi.zero_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply] <;>
      ring
  have hz06 : -((ax6 - ax0) ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃)) =
      az a₃ b₃ c₃ G ax0 - az a₃ b₃ c₃ G ax6 := by
    simp only [az, dotProduct_fin3, Pi.sub_apply]; ring
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hzero, zero_dotProduct, mul_zero, add_zero, hz06] at hblk40
  linear_combination gamma''' * hblk40

/-- `(PSI-G4-3)`:
with `w_{G4_3} - w_{G4_2} = gamma' • (n₆₄ × G (x₄ - x₆))` (note: `x₄ - x₆`, not `x₆ - x₄`)
and `w_{T_{64}} - w_{C_2} = gamma • (n₆₄ × G (x₄ - x₆))`,
`gamma * (Psi_{L1, G4_3} - Psi_{L1, G4_2}) = gamma' * (Psi_{L1, T64} - D_{L1}^+)`. -/
theorem a193_psi_g4_3 (G : Matrix (Fin 3) (Fin 3) ℝ)
    (gamma' : ℝ) (σ w_G4_2 w_G4_3 w_C2 w_T64 : Fin 3 → ℝ)
    (hG4 : w_G4_3 - w_G4_2 = gamma' • cross3 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax4 a₄ b₄ c₄ - ax6)))
    (hT64 : w_T64 - w_C2 = lgamma a₃ b₃ c₃ a₅ b₅ c₅ •
      cross3 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax4 a₄ b₄ c₄ - ax6))) :
    lgamma a₃ b₃ c₃ a₅ b₅ c₅ * (σ ⬝ᵥ w_G4_3 - σ ⬝ᵥ w_G4_2) =
      gamma' * (σ ⬝ᵥ w_T64 - σ ⬝ᵥ w_C2) := by
  have h1 : σ ⬝ᵥ w_G4_3 - σ ⬝ᵥ w_G4_2 =
      gamma' * (σ ⬝ᵥ cross3 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax4 a₄ b₄ c₄ - ax6))) := by
    rw [← dotProduct_sub, hG4, dotProduct_smul, smul_eq_mul]
  have h2 : σ ⬝ᵥ w_T64 - σ ⬝ᵥ w_C2 =
      lgamma a₃ b₃ c₃ a₅ b₅ c₅ *
        (σ ⬝ᵥ cross3 (an64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (ax4 a₄ b₄ c₄ - ax6))) := by
    rw [← dotProduct_sub, hT64, dotProduct_smul, smul_eq_mul]
  rw [h1, h2]
  ring

end FrameL1

/-! ### 4. 5-gon `L2` Newell Decomposition -/

/-- Inserting `w_{T_{64}}` between `w_{C_1}` and `w_{C_2}` in the 4-gon `(w_{C_1}, w_{C_2}, w_{C_3}, w_{C_4})`
adds `(w_{T_{64}} - w_{C_2}) × (w_{C_2} - w_{C_1})` to the Newell normal `sigma_{L1}`. -/
theorem newell_5gon_insert (w1 w_star w2 w3 w4 : Fin 3 → ℝ) :
    (cross3 w1 w_star + cross3 w_star w2 + cross3 w2 w3 + cross3 w3 w4 + cross3 w4 w1) =
      (cross3 w1 w2 + cross3 w2 w3 + cross3 w3 w4 + cross3 w4 w1) +
      cross3 (w_star - w2) (w2 - w1) := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

/-- **HT125 NOTE (i):** For `sigma⁺ := -(Newell sum of w_i)`, inserting `w_* = w_{T₆₄}` between
`w₁ = w_{C₁}` and `w₂ = w_{C₂}` subtracts `(w_* - w₂) × (w₂ - w₁)`:
`sigma_{L2}⁺ = sigma_{L1}⁺ - (w_{T₆₄} - w_{C₂}) × (w_{C₂} - w_{C₁})`. -/
theorem sigmaL2_pos_eq (w1 w_star w2 w3 w4 : Fin 3 → ℝ) :
    -(cross3 w1 w_star + cross3 w_star w2 + cross3 w2 w3 + cross3 w3 w4 + cross3 w4 w1) =
      -(cross3 w1 w2 + cross3 w2 w3 + cross3 w3 w4 + cross3 w4 w1) -
      cross3 (w_star - w2) (w2 - w1) := by
  rw [newell_5gon_insert]
  ext k; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; ring

/-! ### 4b. `(ADJ-MAG)` Readings for `Q₂, F₅₂, Pa₆₄, E₆₄` (`HT125 NOTE`) -/

section AdjReadings

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

/-- `(ADJ-MAG)` reading for `B₅₂`:
`Q₂ = (e₁ × n₅₂)ᵀ G e₂₆`, `F₅₂ = (e₁ × n₅₂)ᵀ G e₅₂`,
and `a₃ * B₅₂(G) = (z₅ - z₂) * Q₂ + F₅₂ * (z₆ - z₂)`. -/
theorem a193_b52_adj_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    a₃ * lB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) *
        (cross3 (Pi.single 0 (1 : ℝ)) (an52 a₃ b₃ c₃ a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ae26)) +
      (cross3 (Pi.single 0 (1 : ℝ)) (an52 a₃ b₃ c₃ a₅ b₅ c₅) ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
        (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) := by
  have hadj := adj_mag hG 0 (ae52 a₅ b₅ c₅) (ae52 a₅ b₅ c₅) ae26 (ac a₃ b₃ c₃)
  have hlB52 : lB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      (ae52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
        (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) +
      ((ax6 - ax2) ⬝ᵥ (G *ᵥ ae52 a₅ b₅ c₅)) *
        (az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) := rfl
  have hBcb : lB52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      cross3 (ae52 a₅ b₅ c₅) ae26 ⬝ᵥ
        (G.adjugate *ᵥ cross3 (ae52 a₅ b₅ c₅) (ac a₃ b₃ c₃)) := by
    have hcb := cauchy_binet_3d hG (ae52 a₅ b₅ c₅) (ae52 a₅ b₅ c₅) ae26 (ac a₃ b₃ c₃)
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    rw [hcb, hlB52]
    simp only [az, ae52, ae26, ac, ax2, ax5, ax6, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]; ring
  have hc0 : ac a₃ b₃ c₃ 0 = a₃ := rfl
  have hn52 : cross3 (ae52 a₅ b₅ c₅) (ac a₃ b₃ c₃) = an52 a₃ b₃ c₃ a₅ b₅ c₅ := rfl
  have hz62 : ae26 ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) = az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2 := by
    simp only [az, ae26, dotProduct_fin3, Pi.sub_apply]; ring
  have hz52 : ae52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      -(az a₃ b₃ c₃ G (ax5 a₅ b₅ c₅) - az a₃ b₃ c₃ G ax2) := by
    simp only [az, ae52, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hc0, hn52, hz62, hz52] at hadj
  rw [hn52] at hBcb
  rw [hBcb, hadj]
  ring

/-- `(ADJ-MAG)` reading for `B₆₄ := (e₆₄ × e₂₆)ᵀ (adj G) n₆₄`:
`Pa₆₄ = -(e₁ × n₆₄)ᵀ G e₂₆`, `E₆₄ = (e₁ × n₆₄)ᵀ G e₆₄`,
and `a₃ * B₆₄(G) = (z₄ - z₆) * Pa₆₄ + E₆₄ * (z₆ - z₂)`. -/
theorem a193_b64_adj_mag {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    a₃ * (cross3 (ae64 a₄ b₄ c₄) ae26 ⬝ᵥ (G.adjugate *ᵥ an64 a₃ b₃ c₃ a₄ b₄ c₄)) =
      (az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax6) *
        (-(cross3 (Pi.single 0 (1 : ℝ)) (an64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ ae26))) +
      (cross3 (Pi.single 0 (1 : ℝ)) (an64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ ae64 a₄ b₄ c₄)) *
        (az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2) := by
  have hadj := adj_mag hG 0 (ae64 a₄ b₄ c₄) (ae64 a₄ b₄ c₄) ae26 (ac a₃ b₃ c₃)
  have hc0 : ac a₃ b₃ c₃ 0 = a₃ := rfl
  have hn64 : cross3 (ae64 a₄ b₄ c₄) (ac a₃ b₃ c₃) = an64 a₃ b₃ c₃ a₄ b₄ c₄ := rfl
  have hz62 : ae26 ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) = az a₃ b₃ c₃ G ax6 - az a₃ b₃ c₃ G ax2 := by
    simp only [az, ae26, dotProduct_fin3, Pi.sub_apply]; ring
  have hz46 : ae64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ac a₃ b₃ c₃) =
      az a₃ b₃ c₃ G (ax4 a₄ b₄ c₄) - az a₃ b₃ c₃ G ax6 := by
    simp only [az, ae64, dotProduct_fin3, Pi.sub_apply]; ring
  rw [hc0, hn64, hz62, hz46] at hadj
  rw [hadj]
  ring

end AdjReadings

/-! ### 5. `CellCert`-Style Positivity Lemma -/

/-- Generic `CellCert`-style positivity lemma:
if `Q = ∑ i ∈ s, l i * d i` with `0 ≤ l i`, `0 < d i` for all `i ∈ s`, and `0 < l i₀`
for some `i₀ ∈ s`, then `0 < Q`. -/
theorem sum_mul_pos_of_nonneg_pos {ι : Type*} (s : Finset ι) (l d : ι → ℝ)
    (hl_nonneg : ∀ i ∈ s, 0 ≤ l i) (hd_pos : ∀ i ∈ s, 0 < d i)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hl_pos : 0 < l i₀) :
    0 < ∑ i ∈ s, l i * d i := by
  have hterm_nonneg : ∀ i ∈ s, 0 ≤ l i * d i :=
    fun i hi => mul_nonneg (hl_nonneg i hi) (le_of_lt (hd_pos i hi))
  have hle : l i₀ * d i₀ ≤ ∑ i ∈ s, l i * d i :=
    Finset.single_le_sum hterm_nonneg hi₀
  exact lt_of_lt_of_le (mul_pos hl_pos (hd_pos i₀ hi₀)) hle

/-! ### 6. Satisfiability Examples -/

/-- Satisfiability example 1: `(S3-POS)` and `(S1-Z0)` on `G = 1` at a rational shape. -/
example :
    let a₃ : ℝ := 1; let b₃ : ℝ := 3/2; let c₃ : ℝ := 1/2
    let a₄ : ℝ := 1; let b₄ : ℝ := -1/2; let c₄ : ℝ := 1
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    0 < absS3 a₃ b₃ c₃ a₄ b₄ c₄ G ∧
    0 < S1 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  simp only [absS3, S1, aN046, an40, ae40, ac, ax0, ax4, ax6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.sub_apply, Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Satisfiability example 2: `sum_mul_pos_of_nonneg_pos` on 2 terms. -/
example :
    0 < ∑ i : Fin 2, (![(2 : ℝ), 0] i) * (![(3 : ℝ), 5] i) :=
  sum_mul_pos_of_nonneg_pos Finset.univ ![(2 : ℝ), 0] ![(3 : ℝ), 5]
    (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num)
    0 (Finset.mem_univ 0) (by norm_num)

end Minimality.AdjMag

#print axioms Minimality.AdjMag.cauchy_binet_3d
#print axioms Minimality.AdjMag.adj_mag
#print axioms Minimality.AdjMag.a193_s3_pos
#print axioms Minimality.AdjMag.a193_s1_z0
#print axioms Minimality.AdjMag.a193_s1_mag
#print axioms Minimality.AdjMag.a193_3d_05b
#print axioms Minimality.AdjMag.a193_s56_eq
#print axioms Minimality.AdjMag.a193_psi_g4_2
#print axioms Minimality.AdjMag.a193_psi_g4_1
#print axioms Minimality.AdjMag.a193_psi_g4_3
#print axioms Minimality.AdjMag.newell_5gon_insert
#print axioms Minimality.AdjMag.sigmaL2_pos_eq
#print axioms Minimality.AdjMag.a193_b52_adj_mag
#print axioms Minimality.AdjMag.a193_b64_adj_mag
#print axioms Minimality.AdjMag.sum_mul_pos_of_nonneg_pos
