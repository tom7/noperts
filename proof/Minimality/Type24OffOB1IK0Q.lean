module

public import Minimality.Type24OffOB1IK0P

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the V2 rim facts `K0V2Rim2` on the K0 tie (job K0RIM, refereed from Carbon's A99 Part 1)

nopert229 notes/RESMAP-OFFOB1.md section K0RIM.

On `T = kJ = 0 ∩ S3` with the tie `⟪x 0 - x 1, d⟫ = 0` (`d = x 6 - x 2`) and `zK 4 ≤ 0`, write
`h v = ⟪x v, x 1 - x 4⟫`, `E = ⟪x 0 - x 1, u⟫`, `B = ⟪x 2 - x 1, u⟫`, `Z = ⟪d, u⟫ = -zK 4` (`u = x 1 - x 4`).
Then `h0 = h1 + E`, `h2 = h1 + B`, `h6 = h2 + Z`, `h4 = h1 + a E + S B + c4 Z`, `h5 = h4 - λ Z`,
`h3 = h0 + s (h4 - h0) + t (h5 - h0)`, and `Q = |d|² (h1 - h4) - Z² > 0` (strict Cauchy–Schwarz: `u ∦ d`).
* The `V2` cell letters are shapes (`k0q_s7`, `k0q_s6`): `236` up iff `(σ - 1) S ≥ a` (level 1),
  `235` up iff `M6 ≥ 0` with `M6 = (σ - 1)(a + S - 1) λ - a s λ - (σ - 1) c5`.
* Three identities (`k0q_algA`, `k0q_algB`, `k0q_algC`; multiplied by `L = |d|²`):
  A: `L (((σ-1)S - a)(h6 - h0) + (a+S)(h6 - h3)) = σ (a+S-1) Q + Z (σ (a+S-1) Z + ((a+S) t λ + σ b4) L)`;
  B: `L ((σ-1)S (h2 - h3) + (a - (σ-1)S)(h5 - h3)) = (σ-1)(a+S-1) Q + Z ((σ-1)(a+S-1) Z + M6 L)`;
  C: `L S (h2 - h5) = (a+S-1) Q + a p L + Z ((a+S-1) Z + ((a+S-1) λ - c5) L)`, with
     `(a+S-1) λ - c5 = b4 + (a - (σ-1)S) λ + (σ λ - 1) S` (`σ λ ≥ 1` is `CbarIn`, `k0o_delta`).
So cell A has `0 < 6` or `3 < 6`, cell B has `3 < 2` or `3 < 5` (for every `p`), and cell C with `p > 0` has `5 < 2`,
all strictly at level 1: **`K0V2Rim2` is a theorem** (`k0q_rim2`).  Residue `K0Q0Res`, chain `OpenSpecialR47`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0Q
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Pure algebra -/

/-- **Cell A identity** (Carbon A99 Thm 1.3 A): `0 < 6` or `3 < 6` along `x 1 - x 4`. -/
theorem k0q_algA {h0 h1 h2 h3 h4 h5 h6 E B Z a b4 c4 l s t L : ℝ}
    (e0 : h0 = h1 + E) (e2 : h2 = h1 + B) (e6 : h6 = h2 + Z)
    (e4 : h4 = h1 + (a * E + (b4 + c4) * B + c4 * Z)) (e5 : h5 = h4 - l * Z)
    (e3 : h3 = h0 + s * (h4 - h0) + t * (h5 - h0))
    (hL : 0 < L) (hQ : 0 < L * (h1 - h4) - Z ^ 2) (hZ : 0 ≤ Z) (ha : 1 ≤ a) (hb4 : 0 < b4) (hc5 : 0 < c4 - l)
    (hl : 0 < l) (hs : 0 < s) (ht : 0 < t) (hA : a ≤ (s + t - 1) * (b4 + c4)) : h0 < h6 ∨ h3 < h6 := by
  have key : L * (((s + t - 1) * (b4 + c4) - a) * (h6 - h0) + (a + (b4 + c4)) * (h6 - h3)) =
      (s + t) * (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) +
        Z * ((s + t) * (a + (b4 + c4) - 1) * Z + ((a + (b4 + c4)) * t * l + (s + t) * b4) * L) := by
    subst e3 e5 e6 e0 e2 e4; ring
  have hS : 0 < a + (b4 + c4) - 1 := by linarith
  have hR : 0 < L * (((s + t - 1) * (b4 + c4) - a) * (h6 - h0) + (a + (b4 + c4)) * (h6 - h3)) := by
    rw [key]
    have h1 : 0 < (s + t) * (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) :=
      mul_pos (mul_pos (by linarith) hS) hQ
    have h2 : 0 ≤ Z * ((s + t) * (a + (b4 + c4) - 1) * Z + ((a + (b4 + c4)) * t * l + (s + t) * b4) * L) := by
      apply mul_nonneg hZ
      have := mul_nonneg (mul_pos (by linarith : (0 : ℝ) < s + t) hS).le hZ
      have := mul_pos (mul_pos (mul_pos (by linarith : (0 : ℝ) < a + (b4 + c4)) ht) hl) hL
      have := mul_pos (mul_pos (by linarith : (0 : ℝ) < s + t) hb4) hL
      nlinarith
    linarith
  have hX := pos_of_mul_pos_right hR hL.le
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ (s + t - 1) * (b4 + c4) - a)
    (by linarith : h6 - h0 ≤ 0)
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ a + (b4 + c4)) (by linarith : h6 - h3 ≤ 0)
  linarith

/-- **Cell B identity** (Carbon A99 Thm 1.3 B): `3 < 2` or `3 < 5` along `x 1 - x 4`, for every `p`. -/
theorem k0q_algB {h0 h1 h2 h3 h4 h5 E B Z a b4 c4 l s t L : ℝ}
    (e0 : h0 = h1 + E) (e2 : h2 = h1 + B) (e4 : h4 = h1 + (a * E + (b4 + c4) * B + c4 * Z))
    (e5 : h5 = h4 - l * Z) (e3 : h3 = h0 + s * (h4 - h0) + t * (h5 - h0))
    (hL : 0 < L) (hQ : 0 < L * (h1 - h4) - Z ^ 2) (hZ : 0 ≤ Z) (ha : 1 ≤ a) (hb4 : 0 < b4) (hc5 : 0 < c4 - l)
    (hl : 0 < l) (hst : 1 < s + t) (hB : (s + t - 1) * (b4 + c4) ≤ a)
    (hM : 0 ≤ (s + t - 1) * (a + (b4 + c4) - 1) * l - a * s * l - (s + t - 1) * (c4 - l)) :
    h3 < h2 ∨ h3 < h5 := by
  have key : L * ((s + t - 1) * (b4 + c4) * (h2 - h3) + (a - (s + t - 1) * (b4 + c4)) * (h5 - h3)) =
      (s + t - 1) * (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) +
        Z * ((s + t - 1) * (a + (b4 + c4) - 1) * Z +
          ((s + t - 1) * (a + (b4 + c4) - 1) * l - a * s * l - (s + t - 1) * (c4 - l)) * L) := by
    subst e3 e5 e0 e2 e4; ring
  have hS : 0 < a + (b4 + c4) - 1 := by linarith
  have hσ : 0 < s + t - 1 := by linarith
  have hR : 0 < L * ((s + t - 1) * (b4 + c4) * (h2 - h3) + (a - (s + t - 1) * (b4 + c4)) * (h5 - h3)) := by
    rw [key]
    have h1 : 0 < (s + t - 1) * (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) := mul_pos (mul_pos hσ hS) hQ
    have h2 : 0 ≤ Z * ((s + t - 1) * (a + (b4 + c4) - 1) * Z +
        ((s + t - 1) * (a + (b4 + c4) - 1) * l - a * s * l - (s + t - 1) * (c4 - l)) * L) := by
      apply mul_nonneg hZ
      have := mul_nonneg (mul_pos hσ hS).le hZ
      have := mul_nonneg hM hL.le
      linarith
    linarith
  have hX := pos_of_mul_pos_right hR hL.le
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ (by linarith : (0 : ℝ) < b4 + c4)).le
    (by linarith : h2 - h3 ≤ 0)
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ a - (s + t - 1) * (b4 + c4))
    (by linarith : h5 - h3 ≤ 0)
  linarith

/-- **Cell C identity** (Carbon A99 Thm 1.3 C): `p > 0` gives `5 < 2` along `x 1 - x 4`. -/
theorem k0q_algC {h0 h1 h2 h4 h5 E B Z a b4 c4 l s t L : ℝ}
    (e0 : h0 = h1 + E) (e2 : h2 = h1 + B) (e4 : h4 = h1 + (a * E + (b4 + c4) * B + c4 * Z))
    (e5 : h5 = h4 - l * Z)
    (hL : 0 < L) (hQ : 0 < L * (h1 - h4) - Z ^ 2) (hZ : 0 ≤ Z) (ha : 1 ≤ a) (hb4 : 0 < b4) (hc5 : 0 < c4 - l)
    (hl : 0 < l) (hσl : 1 ≤ (s + t) * l) (hC : (s + t - 1) * (b4 + c4) ≤ a) (hp : 0 < h5 - h0) : h5 < h2 := by
  have key : L * ((b4 + c4) * (h2 - h5)) =
      (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) + a * (h5 - h0) * L +
        Z * ((a + (b4 + c4) - 1) * Z + ((a + (b4 + c4) - 1) * l - (c4 - l)) * L) := by
    subst e5 e0 e2 e4; ring
  have e7 : (a + (b4 + c4) - 1) * l - (c4 - l) =
      b4 + (a - (s + t - 1) * (b4 + c4)) * l + ((s + t) * l - 1) * (b4 + c4) := by ring
  have hS : 0 < a + (b4 + c4) - 1 := by linarith
  have h7 : b4 ≤ (a + (b4 + c4) - 1) * l - (c4 - l) := by
    rw [e7]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ a - (s + t - 1) * (b4 + c4)) hl.le
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (s + t) * l - 1) (by linarith : (0 : ℝ) ≤ b4 + c4)
    linarith
  have hR : 0 < L * ((b4 + c4) * (h2 - h5)) := by
    rw [key]
    have h1 : 0 < (a + (b4 + c4) - 1) * (L * (h1 - h4) - Z ^ 2) := mul_pos hS hQ
    have h2 : 0 ≤ a * (h5 - h0) * L := (mul_pos (mul_pos (by linarith) hp) hL).le
    have h3 : 0 ≤ Z * ((a + (b4 + c4) - 1) * Z + ((a + (b4 + c4) - 1) * l - (c4 - l)) * L) := by
      apply mul_nonneg hZ
      have := mul_nonneg hS.le hZ
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (a + (b4 + c4) - 1) * l - (c4 - l)) hL.le
      linarith
    linarith
  have hX := pos_of_mul_pos_right (pos_of_mul_pos_right hR hL.le) (by linarith : (0 : ℝ) ≤ b4 + c4)
  linarith

/-! ### The frame on the tie -/

/-- **The depths along `u = x 1 - x 4` on the tie** in terms of `E = ⟪x 0 - x 1, u⟫`, `B = ⟪x 2 - x 1, u⟫`,
`Z = ⟪x 6 - x 2, u⟫ = -zK 4`, and strict Cauchy–Schwarz `|d|² (h1 - h4) > Z²`. -/
theorem k0q_frame (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) :
    ⟪x 0, x 1 - x 4⟫ = ⟪x 1, x 1 - x 4⟫ + ⟪x 0 - x 1, x 1 - x 4⟫ ∧ ⟪x 2, x 1 - x 4⟫ = ⟪x 1, x 1 - x 4⟫ + ⟪x 2 - x 1, x 1 - x 4⟫ ∧
      ⟪x 6, x 1 - x 4⟫ = ⟪x 2, x 1 - x 4⟫ + ⟪x 6 - x 2, x 1 - x 4⟫ ∧
      ⟪x 4, x 1 - x 4⟫ = ⟪x 1, x 1 - x 4⟫ + (oblX0 x 4 * ⟪x 0 - x 1, x 1 - x 4⟫ + (oblX2 x 4 + oblX6 x 4) * ⟪x 2 - x 1, x 1 - x 4⟫ +
        oblX6 x 4 * ⟪x 6 - x 2, x 1 - x 4⟫) ∧
      ⟪x 5, x 1 - x 4⟫ = ⟪x 4, x 1 - x 4⟫ - (oblX2 x 5 - oblX2 x 4) * ⟪x 6 - x 2, x 1 - x 4⟫ ∧
      ⟪x 6 - x 2, x 1 - x 4⟫ = -zK x 4 ∧
      0 < ⟪x 6 - x 2, x 6 - x 2⟫ * (⟪x 1, x 1 - x 4⟫ - ⟪x 4, x 1 - x 4⟫) - ⟪x 6 - x 2, x 1 - x 4⟫ ^ 2 := by
  set u := x 1 - x 4 with hu0
  have hu : ⟪x 6 - x 2, u⟫ = -zK x 4 := by
    have c1 := real_inner_comm (x 1) (x 6)
    have c2 := real_inner_comm (x 4) (x 6)
    have c3 := real_inner_comm (x 1) (x 2)
    have c4 := real_inner_comm (x 4) (x 2)
    have c5 := real_inner_comm (x 0) (x 6)
    have c6 := real_inner_comm (x 0) (x 2)
    simp only [u, zK, inner_sub_left, inner_sub_right] at h01 ⊢
    linarith
  have r4 := rep_inner F 4 u
  have p5 := e40_par F hkJ hS3 h4 u
  refine ⟨by rw [inner_sub_left]; ring, by rw [inner_sub_left]; ring, by rw [inner_sub_left]; ring, ?_, ?_, hu, ?_⟩
  · simp only [inner_sub_left] at r4 ⊢; linarith
  · simp only [inner_sub_left] at p5 ⊢; linarith
  · -- `w = L u - Z d` is non-zero (`⟪N 5, w⟫ = L ⟪N 5, u⟫ > 0`) and `⟪w, w⟫ = L Q`
    set d := x 6 - x 2 with hd
    set L := ⟪d, d⟫
    set Z := ⟪d, u⟫
    have hL : 0 < L := k0k_D F
    have hN : 0 < ⟪F.N 5, u⟫ := by
      simp only [u]; rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 4 (by decide)]
    have hNd : ⟪F.N 5, d⟫ = 0 := by
      rw [hd, F.inner_sub, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
    have hw : L • u - Z • d ≠ 0 := by
      intro h
      have := congrArg (fun w => ⟪F.N 5, w⟫) h
      simp only [inner_sub_right, real_inner_smul_right, hNd, inner_zero_right] at this
      nlinarith [mul_pos hL hN]
    have hww := real_inner_self_pos.mpr hw
    have e : ⟪L • u - Z • d, L • u - Z • d⟫ = L * (L * ⟪u, u⟫ - Z ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      have hc : ⟪u, d⟫ = Z := real_inner_comm d u
      have hdd : ⟪d, d⟫ = L := rfl
      rw [hc, hdd]; ring
    have huu : ⟪u, u⟫ = ⟪x 1, u⟫ - ⟪x 4, u⟫ := by simp only [u]; rw [inner_sub_left]
    rw [e, huu] at hww
    exact pos_of_mul_pos_right hww hL.le

/-! ### The cell letters of `V2` as shapes -/

/-- `236` along `x 1 - x 4`: `a3 ⟪N 7, u⟫ = f7(x 1) (a - (σ - 1) S)`. -/
theorem k0q_s7 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ =
      F.f 7 (x 1) * (oblX0 x 4 - (s + t - 1) * (oblX2 x 4 + oblX6 x 4)) := by
  obtain ⟨-, -, -, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 h4 hbr hdec
  have g3 := M4.fac_eval F 7 3
  have g4 := M4.fac_eval F 7 4
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at g3 g4
  rw [F.zero 7 3 (by decide)] at g3
  have key7 : oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ = F.f 7 (x 1) *
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) := by
    rw [F.inner_sub]
    linear_combination (-(oblX0 x 3)) * g4 + (oblX0 x 4) * g3
  rw [key7, ha3, hb3, hc3]; ring

/-- `235` along `x 1 - x 4`: `(σ - 1)(a - 1 + S) ⟪N 6, u⟫ = -f6(x 6) M6`. -/
theorem k0q_s6 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, x 1 - x 4⟫ = -F.f 6 (x 6) *
      ((s + t - 1) * (oblX0 x 4 + (oblX2 x 4 + oblX6 x 4) - 1) * (oblX2 x 5 - oblX2 x 4) -
        oblX0 x 4 * s * (oblX2 x 5 - oblX2 x 4) - (s + t - 1) * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4))) := by
  have p := k0k_par F hkJ hS3 h4 (F.N 6)
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at p
  have d := congrArg (fun w => ⟪F.N 6, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at d
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at d
  have ev := M4.fac_eval F 6 4
  rw [F.zero 6 2 (by decide)] at ev
  have E1 : F.f 6 (x 4) - (oblX2 x 5 - oblX2 x 4) * F.f 6 (x 6) = 0 := by linarith
  have E2 : (s + t - 1) * F.f 6 (x 0) - s * F.f 6 (x 4) = 0 := by linarith
  have E3 : F.f 6 (x 4) - (F.f 6 (x 1) + oblX0 x 4 * (F.f 6 (x 0) - F.f 6 (x 1)) + oblX2 x 4 * (0 - F.f 6 (x 1)) +
      oblX6 x 4 * (F.f 6 (x 6) - F.f 6 (x 1))) = 0 := by linarith
  rw [F.inner_sub]
  linear_combination (s * oblX0 x 4 - (s + t - 1) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4)) * E1 +
    (oblX0 x 4) * E2 + (s + t - 1) * E3

/-- Level-1 strict comparison gives the lex comparison in `V2`. -/
theorem k0q_lt (F : S0xFac 9 s0x_S24 x) {a b : Fin 7} (h : ⟪x a, x 1 - x 4⟫ < ⟪x b, x 1 - x 4⟫) :
    LexLt3 (zN F a) (zN F b) :=
  Or.inl (by show 0 < ⟪x b, x 1 - x 4⟫ - ⟪x a, x 1 - x 4⟫; linarith)

/-! ### `K0V2Rim2` -/

/-- **Lemma K0V2R: `K0V2Rim2` holds** on the tie with `zK 4 ≤ 0`, under `CbarIn` and the frame brackets
(Carbon A99 Part 1, refereed: `k0q_algA` / `k0q_algB` / `k0q_algC` on `k0q_frame`, cells by `k0q_s7` / `k0q_s6`). -/
theorem k0q_rim2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : CbarIn x) (hz4 : zK x 4 ≤ 0) : K0V2Rim2 F := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 h4 hbr hdec
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have ha3p : 0 < oblX0 x 3 := T.X0_pos (by decide)
  rw [hc5e] at hc5
  -- `σ λ ≥ 1` (`CbarIn`)
  have hσl : 1 ≤ (s + t) * (oblX2 x 5 - oblX2 x 4) := by
    have hc5' : 0 < oblX6 x 5 := T.X6_pos (by decide)
    obtain ⟨hw3, hw4, hw5, hD⟩ := hC
    have e3 : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
      rw [omega3, div_mul_cancel₀ _ ha3p.ne']
    have e4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
      rw [omega4, div_mul_cancel₀ _ hb4.ne']
    have e5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
      rw [omega5, div_mul_cancel₀ _ hc5'.ne']
    rw [ha3, hb3, hc3] at e3
    rw [hc5e, hA5] at e5
    exact k0o_delta h4 hb4 hc5 hl hs ht e3 e4 (by rw [e5]; ring) hD
  -- the bracket `(σ - 1) c4 < a t λ`
  rw [ha3, hc3] at hb1
  have hbt : (s + t - 1) * oblX6 x 4 < oblX0 x 4 * t * (oblX2 x 5 - oblX2 x 4) := by
    have e : oblX0 x 4 * (s * oblX6 x 4 + t * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4))) -
        (1 + (s + t) * (oblX0 x 4 - 1)) * oblX6 x 4 =
        (s + t - 1) * oblX6 x 4 - oblX0 x 4 * t * (oblX2 x 5 - oblX2 x 4) := by ring
    linarith
  -- the depths
  obtain ⟨e0, e2, e6, e4, e5, hZ, hQ⟩ := k0q_frame F hkJ hS3 h4 h01
  have hZ0 : 0 ≤ ⟪x 6 - x 2, x 1 - x 4⟫ := by rw [hZ]; linarith
  have e3 : ⟪x 3, x 1 - x 4⟫ = ⟪x 0, x 1 - x 4⟫ + s * (⟪x 4, x 1 - x 4⟫ - ⟪x 0, x 1 - x 4⟫) +
      t * (⟪x 5, x 1 - x 4⟫ - ⟪x 0, x 1 - x 4⟫) := by
    have d := congrArg (fun w => ⟪w, x 1 - x 4⟫) hdec
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at d
    linarith
  have hL := k0k_D F
  -- the cell shapes
  have s7 := k0q_s7 F hkJ hS3 h4 hbr hdec
  have s6 := k0q_s6 F hkJ hS3 h4 hdec
  have k7 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have k6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have hM0 : 0 < (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) := mul_pos (by linarith) (by linarith)
  have up7 : 0 ≤ ⟪F.N 7, x 1 - x 4⟫ → oblX0 x 4 ≤ (s + t - 1) * (oblX2 x 4 + oblX6 x 4) := fun h => by
    by_contra hc; push Not at hc
    have : oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ < 0 := by rw [s7]; exact mul_neg_of_neg_of_pos k7 (by linarith)
    linarith [mul_nonneg ha3p.le h]
  have dn7 : ⟪F.N 7, x 1 - x 4⟫ ≤ 0 → (s + t - 1) * (oblX2 x 4 + oblX6 x 4) ≤ oblX0 x 4 := fun h => by
    by_contra hc; push Not at hc
    have : 0 < oblX0 x 3 * ⟪F.N 7, x 1 - x 4⟫ := by rw [s7]; exact mul_pos_of_neg_of_neg k7 (by linarith)
    linarith [mul_nonpos_iff.2 (Or.inl ⟨ha3p.le, h⟩)]
  obtain ⟨M6, hM6⟩ : ∃ M : ℝ, M = (s + t - 1) * (oblX0 x 4 + (oblX2 x 4 + oblX6 x 4) - 1) *
      (oblX2 x 5 - oblX2 x 4) - oblX0 x 4 * s * (oblX2 x 5 - oblX2 x 4) -
      (s + t - 1) * (oblX6 x 4 - (oblX2 x 5 - oblX2 x 4)) := ⟨_, rfl⟩
  rw [← hM6] at s6
  have up6 : 0 ≤ ⟪F.N 6, x 1 - x 4⟫ → 0 ≤ M6 := fun h => by
    by_contra hc; push Not at hc
    have : (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, x 1 - x 4⟫ < 0 := by
      rw [s6]; exact mul_neg_of_pos_of_neg (by linarith) hc
    linarith [mul_nonneg hM0.le h]
  have dn6 : ⟪F.N 6, x 1 - x 4⟫ ≤ 0 → M6 ≤ 0 := fun h => by
    by_contra hc; push Not at hc
    have : 0 < (s + t - 1) * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, x 1 - x 4⟫ := by
      rw [s6]; exact mul_pos (by linarith) hc
    linarith [mul_nonpos_iff.2 (Or.inl ⟨hM0.le, h⟩)]
  have hM6' : M6 = ((s + t - 1) * (oblX2 x 4 + oblX6 x 4) - oblX0 x 4) * (oblX2 x 5 - oblX2 x 4) +
      (oblX0 x 4 * t * (oblX2 x 5 - oblX2 x 4) - (s + t - 1) * oblX6 x 4) := by rw [hM6]; ring
  have cellB : (s + t - 1) * (oblX2 x 4 + oblX6 x 4) ≤ oblX0 x 4 → 0 ≤ M6 →
      ⟪x 3, x 1 - x 4⟫ < ⟪x 2, x 1 - x 4⟫ ∨ ⟪x 3, x 1 - x 4⟫ < ⟪x 5, x 1 - x 4⟫ := fun hB hM =>
    k0q_algB e0 e2 e4 e5 e3 hL hQ hZ0 h4 hb4 hc5 hl hst hB (by rw [← hM6]; exact hM)
  refine ⟨fun l7 _ => ?_, fun l6 l7 => ?_, fun l6 hp => ?_⟩
  · rcases k0q_algA e0 e2 e6 e4 e5 e3 hL hQ hZ0 h4 hb4 hc5 hl hs ht (up7 (k0o_lex1 l7)) with h | h
    · exact Or.inl (k0q_lt F h)
    · exact Or.inr (Or.inl (k0q_lt F h))
  · have a7 : 0 ≤ -⟪F.N 7, x 1 - x 4⟫ := k0o_lex1 l7
    have hB := dn7 (by linarith)
    have hM := up6 (k0o_lex1 l6)
    rcases cellB hB hM with h | h
    · exact ⟨Or.inr (Or.inr (k0q_lt F h)), fun _ => Or.inr (Or.inr (k0q_lt F h))⟩
    · exact ⟨Or.inr (Or.inl (k0q_lt F h)), fun _ => Or.inr (Or.inl (k0q_lt F h))⟩
  · have a6 : 0 ≤ -⟪F.N 6, x 1 - x 4⟫ := k0o_lex1 l6
    have hM := dn6 (by linarith)
    have hCC : (s + t - 1) * (oblX2 x 4 + oblX6 x 4) ≤ oblX0 x 4 := by
      by_contra hc; push Not at hc
      linarith [mul_pos (by linarith : (0 : ℝ) < (s + t - 1) * (oblX2 x 4 + oblX6 x 4) - oblX0 x 4) hl]
    have hp' : 0 < ⟪x 5, x 1 - x 4⟫ - ⟪x 0, x 1 - x 4⟫ := by
      simp only [k0oP, inner_sub_right] at hp ⊢; linarith
    exact Or.inl (k0q_lt F (k0q_algC e0 e2 e4 e5 hL hQ hZ0 h4 hb4 hc5 hl hσl hCC hp'))

/-! ### The residue and the K0 tie -/

/-- What is left of the K0 tie after K0RIM: `zK 5 ≤ 0`, a K0I tie, `a4 = 1`, `zK 4 > 0` and `K0V1Rim` failing
(the `zK 4 ≤ 0` branch is gone: `k0q_rim2`). -/
def K0Q0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ oblX0 x 4 = 1 ∧ 0 < zK x 4 ∧ ¬ K0V1Rim F

/-- **`K0P0Res` gives `K0Q0Res`** under `CbarIn` and the frame brackets (`k0q_rim2`). -/
theorem k0Q0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : CbarIn x)
    (hP : K0P0Res F) : K0Q0Res F := by
  intro hkJ hS3 h01
  obtain ⟨hz5, hT, hor⟩ := hP hkJ hS3 h01
  rcases hor with h | h
  · exact ⟨hz5, hT, h.1, h.2.1, h.2.2⟩
  · exact absurd (k0q_rim2 F hkJ hS3 h4 hbr hb1 h01 hs ht hst hdec hC h.1) h.2

/-- **The K0 tie piece is empty given `K0V1Rim`** (the `K0V2Rim2` hypothesis of `k0_tie_empty_of_rim` is now a
theorem). -/
theorem k0_tie_empty_of_v1 (F : S0xFac 9 s0x_S24 x) (hQ : K0Q0Res F) (h1 : K0V1Rim F) :
    ¬ (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ F.f 3 (x 2) = F.f 3 (x 6) ∧
      ⟪x 0 - x 1, x 2 - x 6⟫ = 0) := by
  rintro ⟨hkJ, hS3, h01⟩
  exact (hQ hkJ hS3 h01).2.2.2.2 h1

/-- `Q45ResWR45` with the K0RIM leftover. -/
def Q45ResWR47 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR45 F ∧ K0Q0Res F

/-- **`Q45ResWR45 ⊆ Q45ResWR47`** under `CbarIn` and the frame brackets. -/
theorem q45ResWR47_of_R45 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (hC : CbarIn x) (h : Q45ResWR45 F) :
    Q45ResWR47 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0Q0Res_of F h4 hbr hb1 hs ht hst hd hC h.2⟩

/-- [OPEN] **The special piece after K0RIM, Rupert form**: `OpenSpecialR45` with `Q45ResWR47` in place of
`Q45ResWR45` (equivalent to it: `openSpecialR47_iff_R45`; the number 46 is unused). -/
def OpenSpecialR47 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR47 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR47 ↔ OpenSpecialR45` (`q45ResWR47_of_R45` with `CbarIn` from `HoleFull`). -/
theorem openSpecialR47_iff_R45 : OpenSpecialR47 ↔ OpenSpecialR45 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR47_of_R45 h4 b3 b1 hF.1.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR47 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R47 (h : OpenSpecialR47) : OpenSpecialQU :=
  openSpecialQU_of_R45 (openSpecialR47_iff_R45.1 h)

/-- [PROVED] Generic + special (after K0RIM) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R47 (h1 : OpenOB1) (h2 : OpenSpecialR47) : Open24Rupert :=
  open24Rupert_of_split_R45 h1 (openSpecialR47_iff_R45.1 h2)

end IK0Q

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR47` (K0RIM). -/
theorem open24Rupert_of_cellCoverEmpty28_R47 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR47) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R45 hN (OSpec.openSpecialR47_iff_R45.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR47`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R47 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR47) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R45 hN (OSpec.openSpecialR47_iff_R45.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR47`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R47 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR47) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R45 hN (OSpec.openSpecialR47_iff_R45.1 hS)

end Minimality.T24.Cell
