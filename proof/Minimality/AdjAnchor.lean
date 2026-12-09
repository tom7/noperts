import Minimality.Farkas3D
import Minimality.PlaneNormalSpin
import Minimality.PointwiseCorner
import Minimality.CellCert
import Minimality.LabelL1
import Minimality.AdjMag

/-!
# Carbon A195 Identities: Optimal Anchor, `L₆₄` Trapezoid, `G4_2` Insertion, Gap 4 Positivity

This file formalizes HT126 (Carbon A195):
1. **`(ADJ-ANCHOR)` and `(B64-CB)`:**
   General anchor identity `(q · c) ((u × w)^T (adj G) (v × c)) = ((q × n)^T G u)(w^T G c) - ((q × n)^T G w)(u^T G c)`,
   specialization to `B₆₄(G)`, and the sweet-spot anchor `q₁₃ := (1 - c₄) e₁ + a₄ e₃` giving `(B64-CB)`.
2. **`(DEL-G4-EX)`:**
   `Delta_{G4} · w_{G4_2} = -det(w_{C_3}, w_{G4_2}, w_{C_4})` and its exact closed form
   `-alpha * alpha' * gamma'' * (v₁ / a₃) * (z₅ - z₆) * S₅₆(G)`.
3. **`D_{L₆₄}` for the `L₆₄` trapezoid:**
   Exact factorization of `det(u₀₅, u₆₄, w_{M₁})` on `(05, 26, 64)` into `(z₀ - z₂) * B₆₄(G)`.
4. **Gap 4 Positivity:**
   `CellCert`-style leaf `Q(G) = ∑ i ∈ s, l i * d i + δ * M_{PD}(G) > 0` for every `G.PosDef`,
   with `M_{PD}(G)` any of `(G 1 1 + G 2 2) * (tr G)^2`, `(adj G) 0 0 * tr G`, or `det G`.
-/

namespace Minimality.AdjAnchor

open Matrix
open Minimality.Farkas3D
open Minimality.LabelL1
open Minimality.AdjMag

/-! ### 1. `(ADJ-ANCHOR)` and `(B64-CB)` -/

/-- Universal `(ADJ-ANCHOR)` identity for any anchor `q : Fin 3 → ℝ` and symmetric `G`,
with `n := cross3 v c`:
`(q ⬝ᵥ c) * ((u × w) ⬝ᵥ (G.adjugate *ᵥ (v × c))) = ((q × n) ⬝ᵥ (G *ᵥ u)) * (w ⬝ᵥ (G *ᵥ c)) - ((q × n) ⬝ᵥ (G *ᵥ w)) * (u ⬝ᵥ (G *ᵥ c))`. -/
theorem adj_anchor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (q u v w c : Fin 3 → ℝ) :
    (q ⬝ᵥ c) * (cross3 u w ⬝ᵥ (G.adjugate *ᵥ cross3 v c)) =
      (cross3 q (cross3 v c) ⬝ᵥ (G *ᵥ u)) * (w ⬝ᵥ (G *ᵥ c)) -
      (cross3 q (cross3 v c) ⬝ᵥ (G *ᵥ w)) * (u ⬝ᵥ (G *ᵥ c)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  rw [cauchy_binet_3d hG u v w c]
  simp only [dotProduct_fin3, Matrix.mulVec, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  rw [hG10, hG20, hG21]
  ring

section FrameA195

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

private def fx0 : Fin 3 → ℝ := ![1, 0, 0]
private def fx2 : Fin 3 → ℝ := ![0, 1, 0]
private def fx6 : Fin 3 → ℝ := ![0, 0, 1]
private def fc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def fx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def fx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def fe52 : Fin 3 → ℝ := fx2 - fx5 a₅ b₅ c₅
private def fe26 : Fin 3 → ℝ := fx6 - fx2
private def fe64 : Fin 3 → ℝ := fx4 a₄ b₄ c₄ - fx6
private def fe40 : Fin 3 → ℝ := fx0 - fx4 a₄ b₄ c₄
private def fe05 : Fin 3 → ℝ := fx5 a₅ b₅ c₅ - fx0

private def fn52 : Fin 3 → ℝ := cross3 (fe52 a₅ b₅ c₅) (fc a₃ b₃ c₃)
private def fn26 : Fin 3 → ℝ := cross3 fe26 (fc a₃ b₃ c₃)
private def fn64 : Fin 3 → ℝ := cross3 (fe64 a₄ b₄ c₄) (fc a₃ b₃ c₃)
private def fn40 : Fin 3 → ℝ := cross3 (fe40 a₄ b₄ c₄) (fc a₃ b₃ c₃)
private def fn05 : Fin 3 → ℝ := cross3 (fe05 a₅ b₅ c₅) (fc a₃ b₃ c₃)

private def fz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ fc a₃ b₃ c₃)

/-- `B₆₄(G) := (e₆₄ × e₂₆)ᵀ (adj G) n₆₄`. -/
def fB64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cross3 (fe64 a₄ b₄ c₄) fe26 ⬝ᵥ (G.adjugate *ᵥ fn64 a₃ b₃ c₃ a₄ b₄ c₄)

/-- Sweet-spot anchor `q₁₃ := (1 - c₄) e₁ + a₄ e₃`. -/
def q13 : Fin 3 → ℝ := ![1 - c₄, 0, a₄]

/-- `(ADJ-ANCHOR)` specialized to `B₆₄(G)`:
`(q · c) * B₆₄(G) = (-(q × n₆₄)ᵀ G e₂₆) * (z₄ - z₆) + ((q × n₆₄)ᵀ G e₆₄) * (z₆ - z₂)`,
together with the two cofactor expansions. -/
theorem a195_b64_anchor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (q : Fin 3 → ℝ) :
    ((q ⬝ᵥ fc a₃ b₃ c₃) * fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (-(cross3 q (fn64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ fe26))) *
        (fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6) +
      (cross3 q (fn64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)) *
        (fz a₃ b₃ c₃ G fx6 - fz a₃ b₃ c₃ G fx2)) ∧
    (cross3 q (fn64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄) =
      (q ⬝ᵥ fc a₃ b₃ c₃) * (fe64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)) -
      (q ⬝ᵥ fe64 a₄ b₄ c₄) * (fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6)) ∧
    (-(cross3 q (fn64 a₃ b₃ c₃ a₄ b₄ c₄) ⬝ᵥ (G *ᵥ fe26)) =
      (q ⬝ᵥ fc a₃ b₃ c₃) * ((fx2 - fx6) ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)) +
      (q ⬝ᵥ fe64 a₄ b₄ c₄) * (fz a₃ b₃ c₃ G fx6 - fz a₃ b₃ c₃ G fx2)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  refine ⟨?_, ?_, ?_⟩
  · have hadj := adj_anchor hG q (fe64 a₄ b₄ c₄) (fe64 a₄ b₄ c₄) fe26 (fc a₃ b₃ c₃)
    have hB : fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
        cross3 (fe64 a₄ b₄ c₄) fe26 ⬝ᵥ
          (G.adjugate *ᵥ cross3 (fe64 a₄ b₄ c₄) (fc a₃ b₃ c₃)) := rfl
    have hn : cross3 (fe64 a₄ b₄ c₄) (fc a₃ b₃ c₃) = fn64 a₃ b₃ c₃ a₄ b₄ c₄ := rfl
    have hz62 : fe26 ⬝ᵥ (G *ᵥ fc a₃ b₃ c₃) = fz a₃ b₃ c₃ G fx6 - fz a₃ b₃ c₃ G fx2 := by
      simp only [fz, fe26, dotProduct_fin3, Pi.sub_apply]; ring
    have hz46 : fe64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ fc a₃ b₃ c₃) =
        fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6 := by
      simp only [fz, fe64, dotProduct_fin3, Pi.sub_apply]; ring
    rw [hB, hadj, hn, hz62, hz46]
    ring
  · simp only [fz, fn64, fe64, fc, fx4, fx6, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]
    ring
  · simp only [fz, fn64, fe64, fe26, fc, fx2, fx4, fx6, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]
    ring

/-- Sweet-spot anchor `q₁₃` satisfies `q₁₃ · e₆₄ = 0` and `q₁₃ · c = (1 - c₄) a₃ + a₄ c₃ = -n₆₄,₂`,
and yields `(B64-CB)`:
`B₆₄(G) = (e₆₄ᵀ G e₆₄) * (z₆ - z₂) + ((x₂ - x₆)ᵀ G e₆₄) * (z₄ - z₆)`. -/
theorem a195_b64_cb {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    (q13 a₄ c₄ ⬝ᵥ fe64 a₄ b₄ c₄ = 0) ∧
    (q13 a₄ c₄ ⬝ᵥ fc a₃ b₃ c₃ = -(fn64 a₃ b₃ c₃ a₄ b₄ c₄ 1)) ∧
    (fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (fe64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)) *
        (fz a₃ b₃ c₃ G fx6 - fz a₃ b₃ c₃ G fx2) +
      ((fx2 - fx6) ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)) *
        (fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [q13, fe64, fx4, fx6, dotProduct_fin3, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [q13, fn64, fe64, fc, fx4, fx6, dotProduct_fin3, Pi.sub_apply,
      cross3_apply_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hcb := cauchy_binet_3d hG (fe64 a₄ b₄ c₄) (fe64 a₄ b₄ c₄) fe26 (fc a₃ b₃ c₃)
    have hB : fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
        cross3 (fe64 a₄ b₄ c₄) fe26 ⬝ᵥ
          (G.adjugate *ᵥ cross3 (fe64 a₄ b₄ c₄) (fc a₃ b₃ c₃)) := rfl
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    rw [hB, hcb]
    simp only [fz, fe64, fe26, fc, fx2, fx4, fx6, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]
    ring

/-! ### 2. `(DEL-G4-EX)` for `G4_2` Insertion -/

/-- For any three vectors `w_C3, w_G4_2, w_C4 : Fin 3 → ℝ`,
`Delta_{G4} := -(w_G4_2 - w_C3) × (w_C4 - w_C3)` satisfies
`Delta_{G4} ⬝ᵥ w_G4_2 = -det3 w_C3 w_G4_2 w_C4`. -/
theorem a195_del_g4_det (w_C3 w_G4_2 w_C4 : Fin 3 → ℝ) :
    (-(cross3 (w_G4_2 - w_C3) (w_C4 - w_C3))) ⬝ᵥ w_G4_2 =
      -(Farkas3D.det3 w_C3 w_G4_2 w_C4) := by
  simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    dotProduct_fin3, Pi.neg_apply, Pi.sub_apply]
  ring

private lemma cross3_cross3_right (a b x : Fin 3 → ℝ) :
    cross3 (cross3 a x) (cross3 b x) = (Farkas3D.det3 a b x) • x := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma cross3_G_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (u v : Fin 3 → ℝ) :
    cross3 (G *ᵥ u) (G *ᵥ v) = G.adjugate *ᵥ cross3 u v := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    rw [hG10, hG20, hG21] <;>
    ring

private lemma det3_fn52_fn05 (x : Fin 3 → ℝ) :
    a₃ * Farkas3D.det3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (fn05 a₃ b₃ c₃ a₅ b₅ c₅) x =
      -(lv1 a₃ b₃ c₃ a₅ b₅ c₅ * (fc a₃ b₃ c₃ ⬝ᵥ x)) := by
  have hlv1 : lv1 a₃ b₃ c₃ a₅ b₅ c₅ =
      fn05 a₃ b₃ c₃ a₅ b₅ c₅ 1 * fn52 a₃ b₃ c₃ a₅ b₅ c₅ 2 -
      fn05 a₃ b₃ c₃ a₅ b₅ c₅ 2 * fn52 a₃ b₃ c₃ a₅ b₅ c₅ 1 := rfl
  rw [hlv1]
  simp only [Farkas3D.det3_eq, fn52, fn05, fe52, fe05, fc, fx0, fx2, fx5,
    dotProduct_fin3, cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det3_fn64_fn05 (x : Fin 3 → ℝ) :
    a₃ * Farkas3D.det3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (fn05 a₃ b₃ c₃ a₅ b₅ c₅) x =
      lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ * (fc a₃ b₃ c₃ ⬝ᵥ x) := by
  have hlv4 : lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ =
      fn64 a₃ b₃ c₃ a₄ b₄ c₄ 1 * fn05 a₃ b₃ c₃ a₅ b₅ c₅ 2 -
      fn64 a₃ b₃ c₃ a₄ b₄ c₄ 2 * fn05 a₃ b₃ c₃ a₅ b₅ c₅ 1 := rfl
  rw [hlv4]
  simp only [Farkas3D.det3_eq, fn64, fn05, fe64, fe05, fc, fx0, fx4, fx5, fx6,
    dotProduct_fin3, cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `(DEL-G4-EX)` closed form (cleared of `a₃`):
`a₃ * (Delta_{G4} ⬝ᵥ w_{G4_2}) = -alpha * alpha' * gamma'' * v₁ * (z₅ - z₆) * S₅₆(G)`. -/
theorem a195_del_g4_ex {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (alpha_c alpha'_c gamma''_c : ℝ) :
    let d := fx6 - fx5 a₅ b₅ c₅
    let w_C3 := alpha_c • cross3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d)
    let w_G4_2 := alpha'_c • cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d)
    let w_C4 := (alpha_c • cross3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d)) +
      gamma''_c • cross3 (fn40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx0))
    a₃ * ((-(cross3 (w_G4_2 - w_C3) (w_C4 - w_C3))) ⬝ᵥ w_G4_2) =
      -(alpha_c * alpha'_c * gamma''_c * lv1 a₃ b₃ c₃ a₅ b₅ c₅ *
        (fz a₃ b₃ c₃ G (fx5 a₅ b₅ c₅) - fz a₃ b₃ c₃ G fx6) *
        S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) := by
  intro d w_C3 w_G4_2 w_C4
  have h1 : (-(cross3 (w_G4_2 - w_C3) (w_C4 - w_C3))) ⬝ᵥ w_G4_2 =
      -(Farkas3D.det3 w_C3 w_G4_2 w_C4) := a195_del_g4_det w_C3 w_G4_2 w_C4
  have h2 : Farkas3D.det3 w_C3 w_G4_2 w_C4 =
      (alpha_c * alpha'_c * gamma''_c) *
        ((cross3 (cross3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d))
            (cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ d))) ⬝ᵥ
          cross3 (fn40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx0))) := by
    simp only [w_C3, w_G4_2, w_C4, Farkas3D.det3_eq,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, cross3_cross3_right, smul_dotProduct, smul_eq_mul]
  have hswap : (G *ᵥ d) ⬝ᵥ cross3 (fn40 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx0)) =
      cross3 (G *ᵥ (fx6 - fx0)) (G *ᵥ d) ⬝ᵥ fn40 a₃ b₃ c₃ a₄ b₄ c₄ := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hS56 : cross3 (G *ᵥ (fx6 - fx0)) (G *ᵥ d) ⬝ᵥ fn40 a₃ b₃ c₃ a₄ b₄ c₄ =
      S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G := by
    rw [cross3_G_symm hG]
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    have hS : S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
        cross3 d (fx0 - fx6) ⬝ᵥ (G.adjugate *ᵥ fn40 a₃ b₃ c₃ a₄ b₄ c₄) := rfl
    have hcross : cross3 (fx6 - fx0) d = cross3 d (fx0 - fx6) := by
      ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, Pi.sub_apply] <;> ring
    rw [hS, hcross]
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]; ring
  have hz56 : fc a₃ b₃ c₃ ⬝ᵥ (G *ᵥ d) =
      -(fz a₃ b₃ c₃ G (fx5 a₅ b₅ c₅) - fz a₃ b₃ c₃ G fx6) := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    simp only [fz, d, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply]
    rw [hG10, hG20, hG21]; ring
  rw [hswap, hS56]
  have hdet := det3_fn52_fn05 a₃ b₃ c₃ a₅ b₅ c₅ (G *ᵥ d)
  rw [hz56] at hdet
  linear_combination -(alpha_c * alpha'_c * gamma''_c * S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) * hdet

/-! ### 3. `D_{L₆₄}` for the `L₆₄` Trapezoid -/

/-- `D_{L₆₄}` for the `B₆₄`-trapezoid `L₆₄` on `(05, 26, 64)` and `(52, 26, 64)` (A190 Addendum / A195 Gap 2):
with `v₆₄ := n₆₄ × G e₆₄`,
`w_{C₁'} = alpha' (n₀₅ × G (x₀ - x₂)) + gamma' (n₆₄ × G (x₆ - x₂))`,
`w_{C₂'} = gamma (n₆₄ × G (x₆ - x₂))`,
`-a₃ * det3 w_{C₁'} w_{C₂'} v₆₄ = alpha' * gamma * v₄ * (z₀ - z₂) * B₆₄(G)`. -/
theorem a195_d_l64 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (alpha'_c gamma'_c : ℝ) :
    let v64 := cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fe64 a₄ b₄ c₄)
    let wC1' := alpha'_c • cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (fx0 - fx2)) +
      gamma'_c • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx2))
    let wC2' := lgamma a₃ b₃ c₃ a₅ b₅ c₅ • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx2));
    -(a₃ * Farkas3D.det3 wC1' wC2' v64) =
      alpha'_c * lgamma a₃ b₃ c₃ a₅ b₅ c₅ * lv4 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
        (fz a₃ b₃ c₃ G fx0 - fz a₃ b₃ c₃ G fx2) * fB64 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  intro v64 wC1' wC2'
  have h1 : Farkas3D.det3 wC1' wC2' v64 =
      (alpha'_c * lgamma a₃ b₃ c₃ a₅ b₅ c₅) *
        (cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (fx0 - fx2)) ⬝ᵥ
          cross3 (cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx2)))
            (cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fe64 a₄ b₄ c₄))) := by
    simp only [wC1', wC2', v64, Farkas3D.det3_eq,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcross_left : ∀ (a b c : Fin 3 → ℝ),
      cross3 (cross3 a b) (cross3 a c) = (Farkas3D.det3 a b c) • a := by
    intro a b c
    ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
        cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring
  rw [h1, hcross_left, dotProduct_smul, smul_eq_mul]
  have hB : Farkas3D.det3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx2)) (G *ᵥ fe64 a₄ b₄ c₄) =
      -(fB64 a₃ b₃ c₃ a₄ b₄ c₄ G) := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    have htrip : Farkas3D.det3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx6 - fx2)) (G *ᵥ fe64 a₄ b₄ c₄) =
        cross3 (G *ᵥ (fx6 - fx2)) (G *ᵥ fe64 a₄ b₄ c₄) ⬝ᵥ fn64 a₃ b₃ c₃ a₄ b₄ c₄ := by
      simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
    rw [htrip, cross3_G_symm hG]
    have hB0 : fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
        cross3 (fe64 a₄ b₄ c₄) fe26 ⬝ᵥ (G.adjugate *ᵥ fn64 a₃ b₃ c₃ a₄ b₄ c₄) := rfl
    have hcross : cross3 (fx6 - fx2) (fe64 a₄ b₄ c₄) = -(cross3 (fe64 a₄ b₄ c₄) fe26) := by
      ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [fe26, Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring
    rw [hB0, hcross]
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct_fin3,
      Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hG10, hG20, hG21]; ring
  have hswap : cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (fx0 - fx2)) ⬝ᵥ
        fn64 a₃ b₃ c₃ a₄ b₄ c₄ =
      Farkas3D.det3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ (fx0 - fx2)) := by
    simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hz02 : fc a₃ b₃ c₃ ⬝ᵥ (G *ᵥ (fx0 - fx2)) =
      fz a₃ b₃ c₃ G fx0 - fz a₃ b₃ c₃ G fx2 := by
    have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
    have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
    have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
    simp only [fz, dotProduct_fin3, Matrix.mulVec, Pi.sub_apply]
    rw [hG10, hG20, hG21]; ring
  rw [hB, hswap]
  have hdet := det3_fn64_fn05 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ (G *ᵥ (fx0 - fx2))
  rw [hz02] at hdet
  linear_combination (alpha'_c * lgamma a₃ b₃ c₃ a₅ b₅ c₅ * fB64 a₃ b₃ c₃ a₄ b₄ c₄ G) * hdet

/-- **HT126 NOTE (iii):** `L₆₄` parallel-edge relations:
with `v₆₄ := n₆₄ × G e₆₄`, `w_{C₃'} - w_{C₂'} = gamma • v₆₄` and `w_{C₄'} - w_{C₁'} = gamma' • v₆₄`
(so with the opposite orientation `G e₆₄ × n₆₄`, both carry `-`). -/
theorem a195_l64_parallel_edges (G : Matrix (Fin 3) (Fin 3) ℝ)
    (alpha_c beta_c gamma_c alpha'_c gamma'_c : ℝ) :
    let v64 := cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fe64 a₄ b₄ c₄)
    let wC1' := alpha'_c • cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ fx0) +
      beta_c • cross3 (fn26 a₃ b₃ c₃) (G *ᵥ fx2) +
      gamma'_c • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fx6)
    let wC4' := alpha'_c • cross3 (fn05 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ fx0) +
      beta_c • cross3 (fn26 a₃ b₃ c₃) (G *ᵥ fx2) +
      gamma'_c • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx4 a₄ b₄ c₄))
    let wC2' := alpha_c • cross3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ fx2) +
      beta_c • cross3 (fn26 a₃ b₃ c₃) (G *ᵥ fx2) +
      gamma_c • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fx6)
    let wC3' := alpha_c • cross3 (fn52 a₃ b₃ c₃ a₅ b₅ c₅) (G *ᵥ fx2) +
      beta_c • cross3 (fn26 a₃ b₃ c₃) (G *ᵥ fx2) +
      gamma_c • cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx4 a₄ b₄ c₄))
    (wC3' - wC2' = gamma_c • v64) ∧ (wC4' - wC1' = gamma'_c • v64) := by
  intro v64 wC1' wC4' wC2' wC3'
  have hdiff : G *ᵥ (fx4 a₄ b₄ c₄) - G *ᵥ fx6 = G *ᵥ fe64 a₄ b₄ c₄ := by
    simp only [fe64, Matrix.mulVec_sub]
  have hcross : cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ (fx4 a₄ b₄ c₄)) -
      cross3 (fn64 a₃ b₃ c₃ a₄ b₄ c₄) (G *ᵥ fx6) = v64 := by
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [v64, fe64, Matrix.mulVec_sub, Pi.sub_apply,
        cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
      ring
  refine ⟨?_, ?_⟩
  · ext k; have := congrFun hcross k
    simp only [wC3', wC2', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination gamma_c * this
  · ext k; have := congrFun hcross k
    simp only [wC4', wC1', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination gamma'_c * this

/-- **HT126 NOTE (one-parameter anchor family):**
for any `q : Fin 3 → ℝ` with `q · c = 1` and `t := q · e₆₄`,
`B₆₄ = (q₆₄ - t (z₄ - z₆)) h + ((x₂ - x₆)ᵀ G e₆₄ + t h)(z₄ - z₆)`
where `h := z₆ - z₂` and `q₆₄ := e₆₄ᵀ G e₆₄` (holds identically for all `t : ℝ`). -/
theorem a195_b64_anchor_family {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (q : Fin 3 → ℝ) (hq : q ⬝ᵥ fc a₃ b₃ c₃ = 1) :
    let t : ℝ := q ⬝ᵥ fe64 a₄ b₄ c₄
    let h : ℝ := fz a₃ b₃ c₃ G fx6 - fz a₃ b₃ c₃ G fx2
    let q64 : ℝ := fe64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄)
    fB64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (q64 - t * (fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6)) * h +
      ((fx2 - fx6) ⬝ᵥ (G *ᵥ fe64 a₄ b₄ c₄) + t * h) *
        (fz a₃ b₃ c₃ G (fx4 a₄ b₄ c₄) - fz a₃ b₃ c₃ G fx6) := by
  intro t h q64
  have hanc := a195_b64_anchor a₃ b₃ c₃ a₄ b₄ c₄ hG q
  rw [hq] at hanc
  rcases hanc with ⟨h1, h2, h3⟩
  rw [one_mul] at h1 h2 h3
  rw [h1, h2, h3]
  ring

end FrameA195

/-! ### 4. Gap 4 Positivity (PD-Only Strict Term for Rank-1 Ray `e₁ e₁ᵀ`) -/

/-- For any positive definite `3 × 3` matrix `G`, every diagonal entry `G i i > 0`. -/
lemma posDef_diag_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (i : Fin 3) :
    0 < G i i := by
  have h := hG.2 (x := Finsupp.single i (1 : ℝ))
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  simpa using h

/-- For any positive definite `3 × 3` matrix `G`, `(G 1 1 + G 2 2) * (Matrix.trace G)^2 > 0`. -/
theorem gap4_mpd_diag_trace_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    0 < (G 1 1 + G 2 2) * (Matrix.trace G) ^ 2 := by
  have h0 := posDef_diag_pos hG 0
  have h1 := posDef_diag_pos hG 1
  have h2 := posDef_diag_pos hG 2
  have htr : 0 < Matrix.trace G := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    linarith
  exact mul_pos (add_pos h1 h2) (sq_pos_of_pos htr)

/-- For any positive definite `3 × 3` matrix `G`, `G.adjugate 0 0 * Matrix.trace G > 0`. -/
theorem gap4_mpd_adj00_trace_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    0 < G.adjugate 0 0 * Matrix.trace G := by
  have h0 := posDef_diag_pos hG 0
  have h1 := posDef_diag_pos hG 1
  have h2 := posDef_diag_pos hG 2
  have htr : 0 < Matrix.trace G := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    linarith
  have hadj00 : 0 < G.adjugate 0 0 := by
    have hdet : 0 < G.det := hG.det_pos
    have hinv : G.adjugate = G.det • G⁻¹ := by
      have := G.mul_adjugate
      have hGinv : IsUnit G.det := hdet.ne'.isUnit
      calc G.adjugate = G⁻¹ * (G * G.adjugate) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGinv, Matrix.one_mul]
        _ = G⁻¹ * (G.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [this]
        _ = G.det • G⁻¹ := by simp
    have hpos_inv : (G⁻¹).PosDef := hG.inv
    have hinv00 : 0 < (G⁻¹) 0 0 := posDef_diag_pos hpos_inv 0
    rw [hinv, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos hdet hinv00
  exact mul_pos hadj00 htr

/-- Generic Gap 4 `CellCert`-style positivity leaf:
if `Q(G) = ∑ i ∈ s, l i * d i + δ * M_PD(G)` with `0 ≤ l i`, `0 ≤ d i` on `s`,
`0 < δ`, and `0 < M_PD(G)` whenever `G.PosDef`, then `0 < Q(G)` for every `G.PosDef`. -/
theorem gap4_pos_of_posDef {ι : Type*} (s : Finset ι)
    (l d : ι → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (δ : ℝ)
    (M_PD : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (hδ : 0 < δ)
    (hM : ∀ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef → 0 < M_PD G)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (hl : ∀ i ∈ s, 0 ≤ l i G) (hd : ∀ i ∈ s, 0 ≤ d i G) :
    0 < (∑ i ∈ s, l i G * d i G) + δ * M_PD G := by
  have hsum : 0 ≤ ∑ i ∈ s, l i G * d i G :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hl i hi) (hd i hi))
  have hstrict : 0 < δ * M_PD G := mul_pos hδ (hM G hG)
  linarith

/-! ### 5. Satisfiability Examples -/

/-- Satisfiability example 1: `(B64-CB)` and `q₁₃ · c > 0` on `G = 1` at rational shape. -/
example :
    let a₃ : ℝ := 1; let b₃ : ℝ := 3/2; let c₃ : ℝ := 1/2
    let a₄ : ℝ := 1; let b₄ : ℝ := 1/2; let c₄ : ℝ := 1/4
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    0 < q13 a₄ c₄ ⬝ᵥ fc a₃ b₃ c₃ ∧
    0 < fB64 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  simp only [q13, fc, fB64, fn64, fe64, fe26, fx2, fx4, fx6,
    Matrix.adjugate_one, Matrix.one_apply, Matrix.mulVec, dotProduct_fin3,
    Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Satisfiability example 2: `gap4_pos_of_posDef` with `M_PD = (G 1 1 + G 2 2) * (tr G)^2`
on `G = 1`. -/
example :
    0 < (∑ i : Fin 1, (fun _ _ => (0 : ℝ)) i (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      (fun _ _ => (0 : ℝ)) i (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
      (1/10 : ℝ) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 + (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2) *
        (Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 := by
  simp [mul_assoc]

end Minimality.AdjAnchor

#print axioms Minimality.AdjAnchor.adj_anchor
#print axioms Minimality.AdjAnchor.a195_b64_anchor
#print axioms Minimality.AdjAnchor.a195_b64_cb
#print axioms Minimality.AdjAnchor.a195_del_g4_det
#print axioms Minimality.AdjAnchor.a195_del_g4_ex
#print axioms Minimality.AdjAnchor.a195_d_l64
#print axioms Minimality.AdjAnchor.a195_l64_parallel_edges
#print axioms Minimality.AdjAnchor.a195_b64_anchor_family
#print axioms Minimality.AdjAnchor.gap4_mpd_diag_trace_pos
#print axioms Minimality.AdjAnchor.gap4_mpd_adj00_trace_pos
#print axioms Minimality.AdjAnchor.gap4_pos_of_posDef
