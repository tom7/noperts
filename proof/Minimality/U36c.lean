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

/-- Bridge: `q < e` at `X(3), X(5)` on the `σ6 < 0` slice. -/
theorem q_lt_e (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0)
    (hq : oblX2 x 3 ≤ 1) (hpr : 1 ≤ oblX0 x 3 + oblX6 x 3) : oblX2 x 3 < oblX2 x 5 := by
  have T := T24.M4.type24OfFac F
  obtain ⟨s, t, hs, ht, -, h0, h2, h6⟩ := T24.A7.lemmaM_coords F
  have hσ' := A584.sig6_form F hC hσ
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have g1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have g3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have e3 := LCCell.lcFval F 4 3
  have e4 := LCCell.lcFval F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e4
  rw [F.zero 4 4 (by decide)] at e4
  have key : oblX2 x 4 * F.f 4 (x 3) = F.f 4 (x 1) *
      (oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1)) := by
    linear_combination (oblX2 x 4) * e3 - (oblX2 x 3) * e4
  have h43 : oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) < oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_pos hb (neg_pos.2 g3), mul_nonneg (neg_nonneg.2 g1.le) (sub_nonneg.2 hn)]
  exact q_lt_e_core hs ht hq0 hq hpr h0 h2 h6 (by linarith) hσ'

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

/-- The single scalar shape hypothesis at `x` (`d ≤ 1` is part of it: it is not derived elsewhere). -/
def S22Pos (x : Fin 7 → ℝ³) : Prop :=
  oblX0 x 5 ≤ 1 ∧ 0 < S22 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x)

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

/-- `S22Pos x ⇒ Z53Shape x` on the `σ6 < 0` slice. -/
theorem z53Shape_of_S22 (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0)
    (hq : oblX2 x 3 ≤ 1) (hpr : 1 ≤ oblX0 x 3 + oblX6 x 3) (hS : S22Pos x) : U36b.Z53Shape x := by
  have T := T24.M4.type24OfFac F
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h5 := hC.2.2.1
  unfold omega5 at h5
  have hde : 0 < oblX0 x 5 + oblX2 x 5 - 1 := (div_pos_iff_of_pos_right hf).1 h5
  have hK : 0 < K53 (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x) := by
    unfold K53; exact add_pos (mul_pos hde hC.1) hf
  exact z53cert_of_S22 hS.1 he hf hC.1 hK (q_lt_e F hC hσ hq hpr) hq hS.2

/-- **`sig6neg_rupert7`**: `U36b.sig6neg_rupert6` with `Z53Shape` replaced by the scalar `S22Pos`. -/
theorem sig6neg_rupert7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585.A585Shape x) (hS' : S22Pos x)
    (hsplit : AxM.LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨
      0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  have hy := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
  have hpr' : 1 ≤ oblX0 x 3 + oblX6 x 3 := by rw [← hy.1, ← hy.2.2]; exact hpr
  exact U36b.sig6neg_rupert6 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
    (z53Shape_of_S22 F hC hσ hq' hpr' hS') hsplit

end Minimality.U36c
