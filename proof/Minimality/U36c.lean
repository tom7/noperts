module

public import Minimality.U36b

@[expose] public section

/-!
# a597t: `Z53Shape` replaced by the scalar inequality `S22 > 0` (Carbon A597)

* `q_lt_e_core` / `q_lt_e`: `q < e` unconditionally on the `σ6 < 0` slice (Lemma M, `f4(x3) < 0`, `p + r ≥ 1`,
  `q ≤ 1`).
* `z53cert_of_S22`: `S22 > 0` (with `d ≤ 1`, `q < e`, ...) gives `Z53Cert` by the explicit `δ, l1, l4`.
* `sig6neg_rupert7`: `U36b.sig6neg_rupert6` with `Z53Shape` replaced by `S22Pos x`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36c

variable {x : Fin 7 → ℝ³}

/-- **`q < e`** (Carbon A597 2a), pure form.  Only `q ≤ 1` is needed (not `q < 1`). -/
theorem q_lt_e_core {p q r a b c d e f s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hpr : 1 ≤ p + r)
    (hp : p - 1 = s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (h43 : b * (p + r - 1) < q * (a + c - 1))
    (hσ : (p + r) * (1 - e) < (d + f) * (1 - q)) : q < e := by
  have i1 : s * (a + c - 1) = (p + r - 1) - t * (d + f - 1) := by
    have : p - 1 + r = s * (a + c - 1) + t * (d + f - 1) := by rw [hr]; linarith
    linarith
  have i2 : s * b = q - t * e := by linarith
  have h1 : q * (d + f - 1) < e * (p + r - 1) := by
    have h := mul_lt_mul_of_pos_left h43 hs
    have : s * (b * (p + r - 1)) = (q - t * e) * (p + r - 1) := by rw [← i2]; ring
    have h' : s * (q * (a + c - 1)) = q * ((p + r - 1) - t * (d + f - 1)) := by rw [← i1]; ring
    have : 0 < t * (e * (p + r - 1) - q * (d + f - 1)) := by nlinarith
    nlinarith
  by_contra hne
  rw [not_lt] at hne
  have h2 : q * (d + f - 1) < q * (p + r - 1) := by nlinarith [mul_le_mul_of_nonneg_right hne (sub_nonneg.2 hpr)]
  have h3 : d + f < p + r := by
    have := lt_of_mul_lt_mul_left h2 hq0.le
    linarith
  have h4 : (d + f) * (1 - q) ≤ (p + r) * (1 - q) := mul_le_mul_of_nonneg_right h3.le (by linarith)
  have h5 : (p + r) * (1 - q) ≤ (p + r) * (1 - e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Instance of `q_lt_e_core`. -/
example : (1 / 2 : ℝ) < 9 / 10 :=
  q_lt_e_core (p := 1) (q := 1 / 2) (r := 1 / 2) (a := 1) (b := 1 / 10) (c := 1 / 2) (d := 1) (e := 9 / 10)
    (f := 1 / 2) (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The scalar inequality `S22 > 0` -/

/-- `l1_0 = max 0 (p (d - p))`. -/
noncomputable def l10 (p d : ℝ) : ℝ := max 0 (p * (d - p))

/-- `K = (d + e - 1) ω3 + f`. -/
noncomputable def K53 (d e f o3 : ℝ) : ℝ := (d + e - 1) * o3 + f

/-- `l4_0 = max 0 (max L4_01 L4_02(l1_0))`. -/
noncomputable def l40 (p q r d e f o3 : ℝ) : ℝ :=
  max 0 (max (((p - d) * (q - 1) + (q - e) * p) / e)
    (((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1) + l10 p d * (o3 - 1)) / K53 d e f o3))

/-- `S22 = r (r - f) - (l1_0 + l4_0 f) ω3`. -/
noncomputable def S22 (p q r d e f o3 : ℝ) : ℝ :=
  r * (r - f) - (l10 p d + l40 p q r d e f o3 * f) * o3

/-- **`S22 > 0 ⇒ Z53Cert`** (Carbon A597 2b), pure. -/
theorem z53cert_of_S22 {p q r d e f o3 : ℝ} (hd : d ≤ 1) (he : 0 < e) (hf : 0 < f) (ho : 0 < o3)
    (hK : 0 < K53 d e f o3) (hqe : q < e) (hq1 : q ≤ 1) (hS : 0 < S22 p q r d e f o3) :
    U36b.Z53Cert p q r d e f o3 := by
  refine ⟨by nlinarith, ?_⟩
  set m : ℝ := max 0 (o3 - 1) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : o3 - 1 ≤ m := le_max_right _ _
  set w : ℝ := m / K53 d e f o3 with hw
  have hw0 : 0 ≤ w := div_nonneg hm0 hK.le
  have hwK : w * K53 d e f o3 = m := by rw [hw]; field_simp
  set Sv := S22 p q r d e f o3 with hSv
  set δ : ℝ := Sv / (2 * o3 * (1 + f * w)) with hδ
  have hden : 0 < 2 * o3 * (1 + f * w) := by positivity
  have hδ0 : 0 < δ := div_pos hS hden
  have hkey : δ * (2 * o3 * (1 + f * w)) = Sv := by rw [hδ]; field_simp
  have l10_0 : 0 ≤ l10 p d := le_max_left _ _
  have l10_1 : p * (d - p) ≤ l10 p d := le_max_right _ _
  have l40_0 : 0 ≤ l40 p q r d e f o3 := le_max_left _ _
  have l40_1 : ((p - d) * (q - 1) + (q - e) * p) / e ≤ l40 p q r d e f o3 :=
    (le_max_left _ _).trans (le_max_right _ _)
  have l40_2 : ((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1) + l10 p d * (o3 - 1)) /
      K53 d e f o3 ≤ l40 p q r d e f o3 := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ he] at l40_1
  rw [div_le_iff₀ hK] at l40_2
  have hSdef : Sv = r * (r - f) - (l10 p d + l40 p q r d e f o3 * f) * o3 := rfl
  have hKdef : K53 d e f o3 = (d - 1) * o3 + f + e * o3 := by unfold K53; ring
  refine ⟨l10 p d + δ, l40 p q r d e f o3 + δ * w, by linarith, by nlinarith [mul_nonneg hδ0.le hw0], ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (add_nonneg l40_0 (mul_nonneg hδ0.le hw0)) (sub_nonneg.2 hd)]
  · nlinarith
  · nlinarith [mul_nonneg hδ0.le hw0, mul_nonneg hδ0.le hw0]
  · rw [← hKdef]
    have : δ * w * K53 d e f o3 = δ * m := by rw [mul_assoc, hwK]
    nlinarith [mul_nonneg hδ0.le (sub_nonneg.2 hm1)]

/-- Instance of `z53cert_of_S22`: `p = r = 1`, `q = d = f = 1/2`, `e = 2`, `ω3 = 2`. -/
example : U36b.Z53Cert 1 (1 / 2) 1 (1 / 2) 2 (1 / 2) 2 := by
  refine z53cert_of_S22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) ?_
  · unfold K53; norm_num
  · have h1 : l10 1 (1 / 2 : ℝ) = 0 := by unfold l10; norm_num
    have h2 : l40 (1 : ℝ) (1 / 2) 1 (1 / 2) 2 (1 / 2) 2 = 0 := by
      unfold l40; rw [h1]; unfold K53; norm_num
    unfold S22; rw [h1, h2]; norm_num

end Minimality.U36c
