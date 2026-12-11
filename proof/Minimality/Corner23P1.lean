module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import Minimality.Corner23Exact
public import Minimality.Farkas3D

@[expose] public section

/-!
# Corner23P1: `P1` Closed Forms of `T023` & Depth-Tilt Half-Spaces (Carbon A186 Part A + A187)

Formalizes:
1. **3D identities `(3D-40)` and `(3D-05)` (`cramer_3d_40`, `cramer_3d_05`, `cramer_3d_40_det3`,
   `cramer_3d_05_det3`):**
   `β • n40 = u4 • n52 + u1 • n64` and `β • n05 = v4 • n52 + v1 • n64` in `Fin 3 → ℝ`.
2. **Six `P1` closed forms (`p1_464`, `p1_552`, `p1_440`, `p1_040`, `p1_005`, `p1_505`) and four
   chord decompositions (`f52_chord_4`, `f64_chord_0`, `f52_chord_0`, `f64_chord_5`):**
   Reuses `Minimality.Corner23Exact` (`row_ex`, `Phi_b`, `Phi_a`, `tau_exact`, `alphaN`, `betaN`,
   `gammaN`), proved for arbitrary `σ` (hence in particular `σ(M) = e₁ + M s_perp(t1can)`).
3. **A187 Part A depth-tilt half-spaces (`hs1_eq_farkas_one_term`, `hs1_pure_tilt_factor`,
   `z2_neg_of_ob1`, `z6_neg_of_ob1`):**
   - `σ ⬝ᵥ cross3 n_i (G *ᵥ (x_v - x_{p_i}))` via `Farkas3D.farkas_one_term`.
   - Exact factorization `(-(e_i ⬝ᵥ σ)) * (z_v(G) - z_{p_i}(G))` for `c ⬝ᵥ σ = 0`, `Gᵀ = G`.
   - Depth-order lemmas `z_2(G) < 0` (for `b₃ < 1`) and `z_6(G) < 0` (for `c₃ < 1`).
-/

namespace Minimality.Corner23P1

open Matrix
open Minimality.Corner23Exact

def y0 : Fin 3 → ℝ := ![1, 0, 0]

/-- 2D minor `n_a 1 * n_b 2 - n_a 2 * n_b 1` (matches `alphaN, betaN, gammaN` in `Corner23Exact`). -/
def det23 (na nb : Fin 3 → ℝ) : ℝ := na 1 * nb 2 - na 2 * nb 1

/-! ### 1. Exact 3D identities `(3D-40)` and `(3D-05)` -/

private lemma cramer_3d_general (c n1 n2 n3 : Fin 3 → ℝ) (hc0 : c 0 ≠ 0)
    (h1 : c ⬝ᵥ n1 = 0) (h2 : c ⬝ᵥ n2 = 0) (h3 : c ⬝ᵥ n3 = 0) :
    det23 n2 n3 • n1 + det23 n3 n1 • n2 + det23 n1 n2 • n3 = 0 := by
  have k1 : (det23 n2 n3 • n1 + det23 n3 n1 • n2 + det23 n1 n2 • n3) 1 = 0 := by
    simp only [det23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have k2 : (det23 n2 n3 • n1 + det23 n3 n1 • n2 + det23 n1 n2 • n3) 2 = 0 := by
    simp only [det23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h0_mul : c 0 * (det23 n2 n3 • n1 + det23 n3 n1 • n2 + det23 n1 n2 • n3) 0 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k1 k2 ⊢
    linear_combination det23 n2 n3 * h1 + det23 n3 n1 * h2 + det23 n1 n2 * h3 -
      c 1 * k1 - c 2 * k2
  have k0 : (det23 n2 n3 • n1 + det23 n3 n1 • n2 + det23 n1 n2 • n3) 0 = 0 :=
    (mul_eq_zero.mp h0_mul).resolve_left hc0
  ext i; fin_cases i <;> simp [k0, k1, k2]

private lemma dot_cross3_self (e c : Fin 3 → ℝ) : c ⬝ᵥ cross3 e c = 0 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **`(3D-40)`:** `β • n40 = u4 • n52 + u1 • n64` in `Fin 3 → ℝ` (under `x3 0 ≠ 0`). -/
theorem cramer_3d_40 (x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n64 := cross3 (x4 - y6) c
    let n40 := cross3 (y0 - x4) c
    let u4 := det23 n64 n40
    let u1 := det23 n40 n52
    betaN n64 n52 • n40 = u4 • n52 + u1 • n64 := by
  intro c n52 n64 n40 u4 u1
  have hc0 : c 0 ≠ 0 := by simp [c, y2]; exact ha3
  have hcr := cramer_3d_general c n52 n64 n40 hc0
    (dot_cross3_self _ _) (dot_cross3_self _ _) (dot_cross3_self _ _)
  have hbeta : det23 n52 n64 = -betaN n64 n52 := by simp [det23, betaN]; ring
  rw [hbeta] at hcr
  ext i
  have := congrFun hcr i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at this ⊢
  linarith

/-- **`(3D-05)`:** `β • n05 = v4 • n52 + v1 • n64` in `Fin 3 → ℝ` (under `x3 0 ≠ 0`). -/
theorem cramer_3d_05 (x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n64 := cross3 (x4 - y6) c
    let n05 := cross3 (x5 - y0) c
    let v4 := det23 n64 n05
    let v1 := det23 n05 n52
    betaN n64 n52 • n05 = v4 • n52 + v1 • n64 := by
  intro c n52 n64 n05 v4 v1
  have hc0 : c 0 ≠ 0 := by simp [c, y2]; exact ha3
  have hcr := cramer_3d_general c n52 n64 n05 hc0
    (dot_cross3_self _ _) (dot_cross3_self _ _) (dot_cross3_self _ _)
  have hbeta : det23 n52 n64 = -betaN n64 n52 := by simp [det23, betaN]; ring
  rw [hbeta] at hcr
  ext i
  have := congrFun hcr i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at this ⊢
  linarith

private def toF3D (v : Fin 3 → ℝ) : Fin 3 → ℝ := v

/-- **`(3D-40)` (3D determinant normalization via `Farkas3D`):** holds unconditionally. -/
theorem cramer_3d_40_det3 (x3 x4 x5 : Fin 3 → ℝ) :
    let c := x3 - y2
    let n52 := Farkas3D.cross3 (y2 - x5) c
    let n64 := Farkas3D.cross3 (x4 - y6) c
    let n40 := Farkas3D.cross3 (y0 - x4) c
    Farkas3D.det3 n64 n52 c • n40 =
      Farkas3D.det3 n64 n40 c • n52 + Farkas3D.det3 n40 n52 c • n64 := by
  intro c n52 n64 n40
  have hcr := Farkas3D.cramer_3d_edges c (y2 - x5) (x4 - y6) (y0 - x4)
  dsimp only at hcr
  have hswap : Farkas3D.det3 n52 n64 c = -Farkas3D.det3 n64 n52 c := by
    simp [Farkas3D.det3_eq]; ring
  rw [hswap] at hcr
  ext i
  have := congrFun hcr i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at this ⊢
  linarith

/-- **`(3D-05)` (3D determinant normalization via `Farkas3D`):** holds unconditionally. -/
theorem cramer_3d_05_det3 (x3 x4 x5 : Fin 3 → ℝ) :
    let c := x3 - y2
    let n52 := Farkas3D.cross3 (y2 - x5) c
    let n64 := Farkas3D.cross3 (x4 - y6) c
    let n05 := Farkas3D.cross3 (x5 - y0) c
    Farkas3D.det3 n64 n52 c • n05 =
      Farkas3D.det3 n64 n05 c • n52 + Farkas3D.det3 n05 n52 c • n64 := by
  intro c n52 n64 n05
  have hcr := Farkas3D.cramer_3d_edges c (y2 - x5) (x4 - y6) (x5 - y0)
  dsimp only at hcr
  have hswap : Farkas3D.det3 n52 n64 c = -Farkas3D.det3 n64 n52 c := by
    simp [Farkas3D.det3_eq]; ring
  rw [hswap] at hcr
  ext i
  have := congrFun hcr i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at this ⊢
  linarith

/-! ### 2. Six `P1` closed forms and four chord decompositions -/

/-- `F_{52}(σ; p; G) := (σ × n52) ⬝ᵥ (G *ᵥ (y2 - x_p))`. -/
def F52 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 xp : Fin 3 → ℝ) : ℝ :=
  cross3 σ n52 ⬝ᵥ (G *ᵥ (y2 - xp))

/-- `F_{64}(σ; p; G) := (σ × n64) ⬝ᵥ (G *ᵥ (y6 - x_p))`. -/
def F64 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n64 xp : Fin 3 → ℝ) : ℝ :=
  cross3 σ n64 ⬝ᵥ (G *ᵥ (y6 - xp))

private lemma cross3_add_left (a b c : Fin 3 → ℝ) :
    cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

private lemma cross3_smul_left (r : ℝ) (a b : Fin 3 → ℝ) :
    cross3 a (r • b) = r • cross3 a b := by
  ext k; fin_cases k <;> simp [cross3] <;> ring

private lemma n52_dot_tau_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    n52 ⬝ᵥ tau_exact G σ n52 n26 n64 =
      A_ex G σ n52 y2 - Phi_b G σ n52 n26 n64 / (3 * alphaN n26 n64) := by
  intro c n52 n26 n64
  have hrow := row_2_52 G σ n52 n26 n64 hal hbe
  simp only [row_ex, A_ex] at hrow ⊢
  have hal' : alphaN n26 n64 ≠ 0 := hal
  field_simp [hal'] at hrow ⊢
  linarith

private lemma n64_dot_tau_ex (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    n64 ⬝ᵥ tau_exact G σ n52 n26 n64 =
      A_ex G σ n64 y6 - Phi_b G σ n52 n26 n64 / (3 * gammaN n52 n26) := by
  intro c n52 n26 n64
  have hrow := row_6_64 G σ n52 n26 n64 hbe hga
  simp only [row_ex, A_ex] at hrow ⊢
  have hga' : gammaN n52 n26 ≠ 0 := hga
  field_simp [hga'] at hrow ⊢
  linarith

/-- **`(P1-464)`:** `-R_{4, 64} = F64(4) + (1/3)(Φ_b / γ)`. -/
theorem p1_464 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c;
    -row_ex G σ n52 n26 n64 n64 x4 =
      F64 G σ n64 x4 + (1 / 3) * (Phi_b G σ n52 n26 n64 / gammaN n52 n26) := by
  intro c n52 n26 n64
  have htau := n64_dot_tau_ex G σ x3 x4 x5 hbe hga
  dsimp only at htau
  simp only [row_ex, F64, A_ex, Matrix.mulVec_sub, dotProduct_sub] at htau ⊢
  have hga' : gammaN n52 n26 ≠ 0 := hga
  field_simp [hga'] at htau ⊢
  linarith

/-- **`(P1-552)`:** `-R_{5, 52} = F52(5) + (1/3)(Φ_b / α)`. -/
theorem p1_552 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c;
    -row_ex G σ n52 n26 n64 n52 x5 =
      F52 G σ n52 x5 + (1 / 3) * (Phi_b G σ n52 n26 n64 / alphaN n26 n64) := by
  intro c n52 n26 n64
  have htau := n52_dot_tau_ex G σ x3 x4 x5 hal hbe
  dsimp only at htau
  simp only [row_ex, F52, A_ex, Matrix.mulVec_sub, dotProduct_sub] at htau ⊢
  have hal' : alphaN n26 n64 ≠ 0 := hal
  field_simp [hal'] at htau ⊢
  linarith

private lemma p1_comb_40 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 xp : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n40 := cross3 (y0 - x4) c
    let u4 := det23 n64 n40
    let u1 := det23 n40 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n40 xp) =
      u4 * F52 G σ n52 xp + u1 * F64 G σ n64 xp +
        (1 / 3) * (u4 / alphaN n26 n64 + u1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 := by
  intro c n52 n26 n64 n40 u4 u1
  have hcr := cramer_3d_40 x3 x4 x5 ha3
  dsimp only at hcr
  have htau52 := n52_dot_tau_ex G σ x3 x4 x5 hal hbe
  have htau64 := n64_dot_tau_ex G σ x3 x4 x5 hbe hga
  dsimp only at htau52 htau64
  have hdot_tau : betaN n64 n52 * (n40 ⬝ᵥ tau_exact G σ n52 n26 n64) =
      u4 * (n52 ⬝ᵥ tau_exact G σ n52 n26 n64) +
      u1 * (n64 ⬝ᵥ tau_exact G σ n52 n26 n64) := by
    have := congrArg (fun v => v ⬝ᵥ tau_exact G σ n52 n26 n64) hcr
    simpa only [smul_dotProduct, add_dotProduct, smul_eq_mul] using this
  have hcross : betaN n64 n52 • cross3 σ n40 = u4 • cross3 σ n52 + u1 • cross3 σ n64 := by
    calc betaN n64 n52 • cross3 σ n40
        = cross3 σ (betaN n64 n52 • n40) := (cross3_smul_left _ _ _).symm
      _ = cross3 σ (u4 • n52 + u1 • n64) := by rw [hcr]
      _ = u4 • cross3 σ n52 + u1 • cross3 σ n64 := by
          rw [cross3_add_left, cross3_smul_left, cross3_smul_left]
  have hdot_G : betaN n64 n52 * (cross3 σ n40 ⬝ᵥ (G *ᵥ xp)) =
      u4 * (cross3 σ n52 ⬝ᵥ (G *ᵥ xp)) + u1 * (cross3 σ n64 ⬝ᵥ (G *ᵥ xp)) := by
    have := congrArg (fun v => v ⬝ᵥ (G *ᵥ xp)) hcross
    simpa only [smul_dotProduct, add_dotProduct, smul_eq_mul] using this
  simp only [row_ex, mul_add]
  rw [hdot_G, hdot_tau, htau52, htau64]
  simp only [F52, F64, A_ex, Matrix.mulVec_sub, dotProduct_sub]
  ring

private lemma p1_comb_05 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 xp : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n05 := cross3 (x5 - y0) c
    let v4 := det23 n64 n05
    let v1 := det23 n05 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n05 xp) =
      v4 * F52 G σ n52 xp + v1 * F64 G σ n64 xp +
        (1 / 3) * (v4 / alphaN n26 n64 + v1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 := by
  intro c n52 n26 n64 n05 v4 v1
  have hcr := cramer_3d_05 x3 x4 x5 ha3
  dsimp only at hcr
  have htau52 := n52_dot_tau_ex G σ x3 x4 x5 hal hbe
  have htau64 := n64_dot_tau_ex G σ x3 x4 x5 hbe hga
  dsimp only at htau52 htau64
  have hdot_tau : betaN n64 n52 * (n05 ⬝ᵥ tau_exact G σ n52 n26 n64) =
      v4 * (n52 ⬝ᵥ tau_exact G σ n52 n26 n64) +
      v1 * (n64 ⬝ᵥ tau_exact G σ n52 n26 n64) := by
    have := congrArg (fun v => v ⬝ᵥ tau_exact G σ n52 n26 n64) hcr
    simpa only [smul_dotProduct, add_dotProduct, smul_eq_mul] using this
  have hcross : betaN n64 n52 • cross3 σ n05 = v4 • cross3 σ n52 + v1 • cross3 σ n64 := by
    calc betaN n64 n52 • cross3 σ n05
        = cross3 σ (betaN n64 n52 • n05) := (cross3_smul_left _ _ _).symm
      _ = cross3 σ (v4 • n52 + v1 • n64) := by rw [hcr]
      _ = v4 • cross3 σ n52 + v1 • cross3 σ n64 := by
          rw [cross3_add_left, cross3_smul_left, cross3_smul_left]
  have hdot_G : betaN n64 n52 * (cross3 σ n05 ⬝ᵥ (G *ᵥ xp)) =
      v4 * (cross3 σ n52 ⬝ᵥ (G *ᵥ xp)) + v1 * (cross3 σ n64 ⬝ᵥ (G *ᵥ xp)) := by
    have := congrArg (fun v => v ⬝ᵥ (G *ᵥ xp)) hcross
    simpa only [smul_dotProduct, add_dotProduct, smul_eq_mul] using this
  simp only [row_ex, mul_add]
  rw [hdot_G, hdot_tau, htau52, htau64]
  simp only [F52, F64, A_ex, Matrix.mulVec_sub, dotProduct_sub]
  ring

/-- **`(P1-440)`:** closed form for row `(4, 40)`. -/
theorem p1_440 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n40 := cross3 (y0 - x4) c
    let u4 := det23 n64 n40
    let u1 := det23 n40 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n40 x4) =
      u4 * F52 G σ n52 x4 + u1 * F64 G σ n64 x4 +
        (1 / 3) * (u4 / alphaN n26 n64 + u1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 :=
  p1_comb_40 G σ x3 x4 x5 x4 ha3 hal hbe hga

/-- **`(P1-040)`:** closed form for row `(0, 40)`. -/
theorem p1_040 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n40 := cross3 (y0 - x4) c
    let u4 := det23 n64 n40
    let u1 := det23 n40 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n40 y0) =
      u4 * F52 G σ n52 y0 + u1 * F64 G σ n64 y0 +
        (1 / 3) * (u4 / alphaN n26 n64 + u1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 :=
  p1_comb_40 G σ x3 x4 x5 y0 ha3 hal hbe hga

/-- **`(P1-005)`:** closed form for row `(0, 05)`. -/
theorem p1_005 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n05 := cross3 (x5 - y0) c
    let v4 := det23 n64 n05
    let v1 := det23 n05 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n05 y0) =
      v4 * F52 G σ n52 y0 + v1 * F64 G σ n64 y0 +
        (1 / 3) * (v4 / alphaN n26 n64 + v1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 :=
  p1_comb_05 G σ x3 x4 x5 y0 ha3 hal hbe hga

/-- **`(P1-505)`:** closed form for row `(5, 05)`. -/
theorem p1_505 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ)
    (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0)
    (hbe : betaN (cross3 (x4 - y6) (x3 - y2)) (cross3 (y2 - x5) (x3 - y2)) ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n05 := cross3 (x5 - y0) c
    let v4 := det23 n64 n05
    let v1 := det23 n05 n52;
    -(betaN n64 n52 * row_ex G σ n52 n26 n64 n05 x5) =
      v4 * F52 G σ n52 x5 + v1 * F64 G σ n64 x5 +
        (1 / 3) * (v4 / alphaN n26 n64 + v1 / gammaN n52 n26) * Phi_b G σ n52 n26 n64 :=
  p1_comb_05 G σ x3 x4 x5 x5 ha3 hal hbe hga

-- Four chord decompositions
theorem f52_chord_4 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0)
    (hal : alphaN (cross3 (y6 - y2) (x3 - y2)) (cross3 (x4 - y6) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    F52 G σ n52 x4 =
      -Phi_b G σ n52 n26 n64 / alphaN n26 n64 + cross3 σ n52 ⬝ᵥ (G *ᵥ (y6 - x4)) := by
  intro c n52 n26 n64
  have hphi := phi_ex G σ x3 x4 x5 ha3
  dsimp only at hphi
  have hal' : alphaN n26 n64 ≠ 0 := hal
  have hvec : y2 - x4 = -(y6 - y2) + (y6 - x4) := by abel
  simp only [F52, hvec, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg]
  rw [hphi]
  field_simp [hal']
  ring

theorem f64_chord_0 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n64 x4 : Fin 3 → ℝ) :
    F64 G σ n64 y0 = F64 G σ n64 x4 + cross3 σ n64 ⬝ᵥ (G *ᵥ (x4 - y0)) := by
  have hvec : y6 - y0 = (y6 - x4) + (x4 - y0) := by abel
  simp only [F64, hvec, Matrix.mulVec_add, dotProduct_add]

theorem f52_chord_0 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ n52 x5 : Fin 3 → ℝ) :
    F52 G σ n52 y0 = F52 G σ n52 x5 + cross3 σ n52 ⬝ᵥ (G *ᵥ (x5 - y0)) := by
  have hvec : y2 - y0 = (y2 - x5) + (x5 - y0) := by abel
  simp only [F52, hvec, Matrix.mulVec_add, dotProduct_add]

theorem f64_chord_5 (G : Matrix (Fin 3) (Fin 3) ℝ) (σ x3 x4 x5 : Fin 3 → ℝ) (ha3 : x3 0 ≠ 0)
    (hga : gammaN (cross3 (y2 - x5) (x3 - y2)) (cross3 (y6 - y2) (x3 - y2)) ≠ 0) :
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    F64 G σ n64 x5 =
      -Phi_a G σ n52 n26 n64 / gammaN n52 n26 + cross3 σ n64 ⬝ᵥ (G *ᵥ (y2 - x5)) := by
  intro c n52 n26 n64
  have hpha := pha_ex G σ x3 x4 x5 ha3
  dsimp only at hpha
  have hga' : gammaN n52 n26 ≠ 0 := hga
  have hvec : y6 - x5 = -(y2 - y6) + (y2 - x5) := by abel
  simp only [F64, hvec, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg]
  rw [hpha]
  field_simp [hga']
  ring

/-! ### 3. A187 Part A depth-tilt half-spaces `(HS-1)`, `(TILT)`, and depth-order lemmas -/

/-- **A187 `(HS-1)` via `Farkas3D.farkas_one_term`:**
`w_i A_i + w_j A_j + w_l A_l = w_i * (σ ⬝ᵥ (n_i × G (x_v - x_{p_i})))`. -/
theorem hs1_eq_farkas_one_term (c n_i n_j n_l : Fin 3 → ℝ)
    (hi : c ⬝ᵥ n_i = 0) (hj : c ⬝ᵥ n_j = 0) (hl : c ⬝ᵥ n_l = 0)
    (σ : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (x_pi x_v : Fin 3 → ℝ) :
    let w_i := Farkas3D.det3 n_j n_l c
    let w_j := Farkas3D.det3 n_l n_i c
    let w_l := Farkas3D.det3 n_i n_j c
    w_i * Farkas3D.rotRHS σ G x_pi n_i +
      w_j * Farkas3D.rotRHS σ G x_v n_j +
      w_l * Farkas3D.rotRHS σ G x_v n_l =
      w_i * (σ ⬝ᵥ cross3 n_i (G *ᵥ (x_v - x_pi))) := by
  intro w_i w_j w_l
  rw [Farkas3D.farkas_one_term c n_i n_j n_l hi hj hl σ G x_pi x_v]
  have htrip : Farkas3D.cross3 σ n_i ⬝ᵥ (G *ᵥ (x_v - x_pi)) =
      σ ⬝ᵥ cross3 n_i (G *ᵥ (x_v - x_pi)) := by
    simp only [Farkas3D.cross3, cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [htrip]

/-- Depth along view `c`: `z_p(G) := x_p ⬝ᵥ (G *ᵥ c)`. -/
def depthZ (G : Matrix (Fin 3) (Fin 3) ℝ) (c xp : Fin 3 → ℝ) : ℝ :=
  xp ⬝ᵥ (G *ᵥ c)

/-- **A187 `(TILT)` factorization:**
When `c ⬝ᵥ σ = 0`, `n_i = cross3 e_i c`, and `Gᵀ = G`,
`σ ⬝ᵥ (n_i × G (x_v - x_{p_i})) = (-(e_i ⬝ᵥ σ)) * (z_v(G) - z_{p_i}(G))`. -/
theorem hs1_pure_tilt_factor (c e_i σ : Fin 3 → ℝ) (hc : c ⬝ᵥ σ = 0)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (x_pi x_v : Fin 3 → ℝ) :
    σ ⬝ᵥ cross3 (cross3 e_i c) (G *ᵥ (x_v - x_pi)) =
      (-(e_i ⬝ᵥ σ)) * (depthZ G c x_v - depthZ G c x_pi) := by
  have h1 : σ ⬝ᵥ cross3 (cross3 e_i c) (G *ᵥ (x_v - x_pi)) =
      cross3 σ (cross3 e_i c) ⬝ᵥ (G *ᵥ (x_v - x_pi)) := by
    simp only [cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hbac : cross3 σ (cross3 e_i c) = -(e_i ⬝ᵥ σ) • c := by
    simp only [dotProduct, Fin.sum_univ_three] at hc ⊢
    ext k; fin_cases k <;> simp [cross3]
    · linear_combination (e_i 0) * hc
    · linear_combination (e_i 1) * hc
    · linear_combination (e_i 2) * hc
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hsymm : c ⬝ᵥ (G *ᵥ (x_v - x_pi)) = depthZ G c x_v - depthZ G c x_pi := by
    simp only [depthZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
      h10, h20, h21]
    ring
  rw [h1, hbac, neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]
  ring

/-- **A187 depth-order lemma on rim `2-6-1-0-5` (`b₃ < 1`):**
Along `c = x₃ - y₂ = ![a₃, b₃ - 1, c₃]`, `z₂(G) = a₃ g₁₂ + (b₃ - 1) g₂₂ + c₃ g₂₃ < 0`
for every symmetric `G` with `g₁₂, g₂₃ ≤ 0 < g₂₂` and `a₃, c₃ ≥ 0, b₃ < 1`. -/
theorem z2_neg_of_ob1 (a3 b3 c3 : ℝ) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (ha3 : 0 ≤ a3) (hb3 : b3 < 1) (hc3 : 0 ≤ c3)
    (hg12 : G 0 1 ≤ 0) (hg23 : G 1 2 ≤ 0) (hg22 : 0 < G 1 1) :
    depthZ G (![a3, b3, c3] - y2) y2 = a3 * G 0 1 + (b3 - 1) * G 1 1 + c3 * G 1 2 ∧
      depthZ G (![a3, b3, c3] - y2) y2 < 0 := by
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hz : depthZ G (![a3, b3, c3] - y2) y2 = a3 * G 0 1 + (b3 - 1) * G 1 1 + c3 * G 1 2 := by
    simp only [depthZ, y2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10]
    ring
  refine ⟨hz, ?_⟩
  rw [hz]
  have h1 : a3 * G 0 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3 hg12
  have h2 : (b3 - 1) * G 1 1 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hb3) hg22
  have h3 : c3 * G 1 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc3 hg23
  linarith

/-- **Mirror on view `36` (`c₃ < 1`):**
Along `c₃₆ = x₃ - y₆ = ![a₃, b₃, c₃ - 1]`, `z₆(G) = a₃ g₁₃ + b₃ g₂₃ + (c₃ - 1) g₃₃ < 0`
for every symmetric `G` with `g₁₃, g₂₃ ≤ 0 < g₃₃` and `a₃, b₃ ≥ 0, c₃ < 1`. -/
theorem z6_neg_of_ob1 (a3 b3 c3 : ℝ) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (ha3 : 0 ≤ a3) (hb3 : 0 ≤ b3) (hc3 : c3 < 1)
    (hg13 : G 0 2 ≤ 0) (hg23 : G 1 2 ≤ 0) (hg33 : 0 < G 2 2) :
    depthZ G (![a3, b3, c3] - y6) y6 = a3 * G 0 2 + b3 * G 1 2 + (c3 - 1) * G 2 2 ∧
      depthZ G (![a3, b3, c3] - y6) y6 < 0 := by
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hz : depthZ G (![a3, b3, c3] - y6) y6 = a3 * G 0 2 + b3 * G 1 2 + (c3 - 1) * G 2 2 := by
    simp only [depthZ, y6, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h20, h21]
    ring
  refine ⟨hz, ?_⟩
  rw [hz]
  have h1 : a3 * G 0 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3 hg13
  have h2 : b3 * G 1 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb3 hg23
  have h3 : (c3 - 1) * G 2 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hc3) hg33
  linarith

/-! ### 4. Satisfiability examples (`thin1` shape & `b₃ < 1` depth-order) -/

/-- Satisfiability example 1: `thin1` near-S1 shape (`x3, x4, x5`), verifying `x3 0 ≠ 0`,
`α, β, γ > 0`, `u4, u1, v4, v1 > 0`, and all six `P1` closed forms + chord identities. -/
example :
    let x3 : Fin 3 → ℝ := ![100145 / 100000, 16685 / 10000, 23570 / 10000]
    let x4 : Fin 3 → ℝ := ![998105 / 1000000, 0, 1287 / 1000]
    let x5 : Fin 3 → ℝ := ![100162 / 100000, 6 / 10, 1 / 10]
    let c := x3 - y2
    let n52 := cross3 (y2 - x5) c
    let n26 := cross3 (y6 - y2) c
    let n64 := cross3 (x4 - y6) c
    let n40 := cross3 (y0 - x4) c
    let n05 := cross3 (x5 - y0) c
    0 < alphaN n26 n64 ∧ 0 < betaN n64 n52 ∧ 0 < gammaN n52 n26 ∧
      0 < det23 n64 n40 ∧ 0 < det23 n40 n52 ∧
      0 < det23 n64 n05 ∧ 0 < det23 n05 n52 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [alphaN, betaN, gammaN, det23, cross3, y0, y2, y6]
    norm_num

/-- Satisfiability example 2: A187 depth-order `z₂ < 0` on a `b₃ < 1` OB1+PD metric `G`. -/
example :
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -1/100, -1/100; -1/100, 1/20, -1/50; -1/100, -1/50, 1/20]
    depthZ G (![1, 4/5, 1/2] - y2) y2 < 0 := by
  dsimp only
  have hG : (!![(1 : ℝ), -1/100, -1/100; -1/100, 1/20, -1/50; -1/100, -1/50, 1/20] :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      !![1, -1/100, -1/100; -1/100, 1/20, -1/50; -1/100, -1/50, 1/20] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  exact (z2_neg_of_ob1 1 (4/5) (1/2) hG (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2

end Minimality.Corner23P1

#print axioms Minimality.Corner23P1.cramer_3d_40
#print axioms Minimality.Corner23P1.cramer_3d_05
#print axioms Minimality.Corner23P1.cramer_3d_40_det3
#print axioms Minimality.Corner23P1.cramer_3d_05_det3
#print axioms Minimality.Corner23P1.p1_464
#print axioms Minimality.Corner23P1.p1_552
#print axioms Minimality.Corner23P1.p1_440
#print axioms Minimality.Corner23P1.p1_040
#print axioms Minimality.Corner23P1.p1_005
#print axioms Minimality.Corner23P1.p1_505
#print axioms Minimality.Corner23P1.f52_chord_4
#print axioms Minimality.Corner23P1.f64_chord_0
#print axioms Minimality.Corner23P1.f52_chord_0
#print axioms Minimality.Corner23P1.f64_chord_5
#print axioms Minimality.Corner23P1.hs1_eq_farkas_one_term
#print axioms Minimality.Corner23P1.hs1_pure_tilt_factor
#print axioms Minimality.Corner23P1.z2_neg_of_ob1
#print axioms Minimality.Corner23P1.z6_neg_of_ob1
