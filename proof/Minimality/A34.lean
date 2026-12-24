module

public import Minimality.NSCrown2
public import Minimality.B2Pos

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.NSCrown Minimality.NSCrown2 Minimality.V025N7

namespace Minimality.A34

variable {x : Fin 7 → ℝ³}

/-! ## (3) `d > 1, s < 1, b4 = b6`: the tie exception closes outside (38) -/

/-- pure order step: with `b4 = b6 < b2, b3` the 5-cycle `2-5-3-4-6` is robustly unimodal outside (38). -/
theorem survivor_lt_tie_pure {b2 b3 b4 b5 b6 : ℝ} (heq : b4 = b6) (h62 : b6 < b2) (h63 : b6 < b3)
    (hA : ¬ RobUni (fun i : ZMod 5 => ![b2, b5, b3, b4, b6] i)) : b5 ≤ b2 ∧ b5 ≤ b3 := by
  by_contra hn
  apply hA
  have hd : b2 < b5 ∨ b3 < b5 := by
    by_contra hh; push Not at hh; exact hn ⟨hh.1, hh.2⟩
  apply ru5_of
  rcases hd with hd | hd <;>
    (repeat' apply And.intro) <;> (rintro ⟨e1, e2, e3, e4⟩; linarith)

/-- (38) from the `s < 1` tie `b4 = b6` (needs `b6 < b2`, `b6 < b3`; `b6 < b3` is `NSCrown.b63`,
`b6 < b2` is the `W`-view row `z6 < z2`). -/
theorem open38_of_lt_tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s < 1) (ht : 0 < t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (heq : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫)
    (h62 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫)
    (h63 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) : Open38 x := by
  obtain ⟨a, b⟩ := survivor_lt_tie_pure heq h62 h63
    (fun h => hnl (f5_sectorA'_lexAny F h5 h7 (n8_lexUp F hx3 ht hs.le) h))
  exact open38_of a b

/-- `CrownResidue` without the `d > 1, s < 1, b4 = b6` exception. -/
def CrownResidue' (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  NS38 x ∨ NS46 x s ∨ (1 < Yf x 5 0 ∧ s = 1 ∧ (P11 x ∨ P8 x ∨ P9h x))

theorem crownResidue'_of {x : Fin 7 → ℝ³} {s : ℝ} (h : CrownResidue x s)
    (hex : 1 < Yf x 5 0 → s < 1 → ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ → NS38 x) :
    CrownResidue' x s := by
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (hex h1 h2 h3)

/-- `crown_reduce_all` with the tie exception removed; the extra input is the row `z6 < z2`
(`b6 < b2`) in the `d > 1` branch (it follows from `b3 <= b2` since `b6 < b3`). -/
theorem crown_reduce_all' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2)
    (hb2d : 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    CrownResidue' x s := by
  refine crownResidue'_of (crown_reduce_all hCR hRN hr hb2d) ?_
  intro hd hs1 heq
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hb2d hd
  have h7 := h7_of_b2 hCR hRN hr (hb2d hd)
  exact ns38_of_open38 (open38_of_lt_tie F hM hs1 ht ((n5_F5_neg_iff F).2 hd) h7 heq (by have := B2Pos.z62_N hCR hRN hr (hb2d hd); simp only [inner_sub_left] at this ⊢; linarith)
    (b63 hCR hRN hr) hnl)

/-! ## (1a) the generalized C-A cut -/

/-- pure algebra of 1a: `R.(C-A) >= 0` from the crown rows. Gram variables `g=A.A, i=-A.B, j=-A.C, X=B.B,
k=-B.C, Y=C.C`; `hRH` is `R.H >= 0`, `hcap` the mirror cap `g + j <= w (Y + j)`. -/
theorem ca_RCA_nonneg {g i j X k Y w p q r : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k) (hw : 0 < w)
    (hp : 0 < p) (hr : 0 < r) (hq : q ≤ 1) (hwp : w * p = q + r - 1)
    (hH : 0 ≤ g - 2 * w * i + w ^ 2 * X)
    (hRH : 0 ≤ p * (g - w * i) + (q - 1) * (-i + w * X) + r * (-j - w * k))
    (hcap : g + j ≤ w * (Y + j)) :
    0 ≤ p * (w * (Y + j) - (g + j)) + (1 - q) * (Y + j + k - i) := by
  have h1 : 0 ≤ p * (w * (Y + j) - (g + j)) := mul_nonneg hp.le (by linarith)
  -- `r (g - w i - w j) >= (1-q) H^2 + w^2 r k >= 0`
  have e : 0 ≤ r * (g - w * i) + (q - 1) * (g - 2 * w * i + w ^ 2 * X) - w * r * (j + w * k) := by
    have : w * (p * (g - w * i) + (q - 1) * (-i + w * X) + r * (-j - w * k)) =
        r * (g - w * i) + (q - 1) * (g - 2 * w * i + w ^ 2 * X) - w * r * (j + w * k) := by
      linear_combination (g - w * i) * hwp
    rw [← this]; exact mul_nonneg hw.le hRH
  have e2 : 0 ≤ r * (g - w * i - w * j) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq) hH, mul_nonneg (mul_nonneg hr.le (mul_self_nonneg w)) hk]
  have e3 : 0 ≤ g - w * i - w * j := nonneg_of_mul_nonneg_right e2 hr
  have e4 : 0 ≤ w * (Y + j + k - i) := by nlinarith [mul_nonneg hw.le hk]
  have e5 : 0 ≤ Y + j + k - i := nonneg_of_mul_nonneg_right e4 hw
  nlinarith [mul_nonneg (sub_nonneg.2 hq) e5]

/-- depth facts of 1a at the view `u = C - A` (then `-B`), as vector statements. -/
theorem ca_depths (A B C : ℝ³) {p q r w : ℝ} (hO2 : ⟪A, C⟫ ≤ 0) (hO3 : ⟪B, C⟫ ≤ 0)
    (hA : A ≠ 0) (hw : 0 < w) (hp : 0 < p) (hr : 0 < r) (hq : q ≤ 1) (hwp : w * p = q + r - 1)
    (hRH : 0 ≤ ⟪p • A + (q - 1) • B + r • C, A + w • B⟫)
    (hcap : ⟪A, A - C⟫ ≤ w * ⟪C, C - A⟫) (hik : 0 < ⟪B, C - A⟫) :
    0 < ⟪-A, C - A⟫ ∧ 0 ≤ ⟪p • A + (q - 1) • B + r • C, C - A⟫ ∧
      0 < ⟪p • A + (q - 1) • B + r • C, -B⟫ := by
  have gpos : 0 < ⟪A, A⟫ := real_inner_self_pos.2 hA
  have hHn : 0 ≤ ⟪A + w • B, A + w • B⟫ := real_inner_self_nonneg
  have cAB : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm _ _
  have cAC : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  have cBC : ⟪C, B⟫ = ⟪B, C⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, cAB, cAC, cBC] at *
  refine ⟨by linarith, ?_, ?_⟩
  · have := ca_RCA_nonneg (g := ⟪A, A⟫) (i := -⟪A, B⟫) (j := -⟪A, C⟫) (X := ⟪B, B⟫) (k := -⟪B, C⟫)
      (Y := ⟪C, C⟫) (w := w) (p := p) (q := q) (r := r) (by linarith) (by linarith) hw hp hr hq hwp
      (by nlinarith) (by nlinarith) (by nlinarith)
    nlinarith
  · have hB0 : 0 ≤ ⟪B, B⟫ := real_inner_self_nonneg (x := B)
    nlinarith [mul_nonneg (sub_nonneg.2 hq) hB0, mul_nonneg hr.le (neg_nonneg.2 hO3)]

/-- rim `0-1-2-3-4`. -/
def rimCA : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

private theorem rimCA_inj : Function.Injective rimCA := by decide

private theorem rimCA_cyc : S0xCycUD s0x_S24 rimCA {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide +kernel

private theorem lexLt3_trans_a34 {p q r : ℝ × ℝ × ℝ} (h1 : LexLt3 p q) (h2 : LexLt3 q r) : LexLt3 p r := by
  rw [HeadAltitude.lexLt3_iff_key] at *
  exact lt_trans h1 h2

/-- lex-positive from a first coordinate `>= 0` and a positive second one. -/
private theorem lp_of_nonneg_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : LexPos3 a b c := by
  rcases ha.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl hb⟩

/-- **1a (the generalized C-A cut).**  On the common crown, `K <= L` (`n6.(x6 - x0) <= 0`, i.e.
`f6 x6 <= f6 x0`) forces `i <= k` (`B.(C-A) <= 0`).  View `(x6 - x0, -(x2 - x1))`, rim `01234`,
up `{1,4,5,7,8}`. Crown inputs in the form used by `NSCrown2` (`R.H >= 0` is `CrownA.2.1`).  Extra
input `hl`: `n4(B) < 0` (that is `l > 0`). -/
theorem ca_cut (F : S0xFac 9 s0x_S24 x) {p q r w : ℝ}
    (hO : OB1 x) (hinj : Function.Injective x) (hw : 0 < w) (hp : 0 < p) (hr : 0 < r) (hq : q ≤ 1)
    (hwp : w * p = q + r - 1)
    (hx3 : x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1))
    (hRH : 0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + w • (x 2 - x 1)⟫)
    (hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ w * ⟪x 6 - x 1, x 6 - x 0⟫)
    (hK : F.f 6 (x 6) ≤ F.f 6 (x 0)) (hl : F.f 4 (x 2) < F.f 4 (x 1))
    (hik : 0 < ⟪x 2 - x 1, x 6 - x 0⟫) : Gen.LexAny F := by
  have hA : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hinj h) (by decide))
  have eC : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have eR : x 3 - x 2 = p • (x 0 - x 1) + (q - 1) • (x 2 - x 1) + r • (x 6 - x 1) := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hx3]; module
  have e10 : x 1 - x 0 = -(x 0 - x 1) := by abel
  have e0A : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have hik' : 0 < ⟪x 2 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ := by rw [← eC]; exact hik
  have hcap' : ⟪x 0 - x 1, (x 0 - x 1) - (x 6 - x 1)⟫ ≤ w * ⟪x 6 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ := by
    rw [← e0A, ← eC]; exact hcap
  have hRH' : 0 ≤ ⟪p • (x 0 - x 1) + (q - 1) • (x 2 - x 1) + r • (x 6 - x 1), (x 0 - x 1) + w • (x 2 - x 1)⟫ := by
    rw [← eR]; exact hRH
  obtain ⟨d01, d23, d23'⟩ := ca_depths (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) hO.2.1 hO.2.2 hA hw hp hr hq hwp
    hRH' hcap' hik'
  rw [← eR, ← eC] at d23
  rw [← eR] at d23'
  rw [← e10, ← eC] at d01
  -- the view
  set u := x 6 - x 0 with hu
  refine ⟨5, inferInstance, rimCA, {1, 4, 5, 7, 8}, {0, 2, 3, 6}, u, -(x 2 - x 1), u, by norm_num,
    rimCA_inj, rimCA_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine lp_tie ?_ ?_
      · rw [hu, F.inner_sub, F.zero 1 6 (by decide), F.zero 1 0 (by decide)]; ring
      · rw [inner_neg_right, F.inner_sub, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
    · refine lp_tie ?_ ?_
      · rw [hu, F.inner_sub, F.zero 4 6 (by decide), F.zero 4 0 (by decide)]; ring
      · rw [inner_neg_right, F.inner_sub]; linarith
    · exact lp_pos (by rw [hu, F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 0 (by decide)])
    · exact lp_pos (by rw [hu, F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 0 (by decide)])
    · exact lp_pos (by rw [hu, F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)])
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (by rw [hu, F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)])
    · exact lp_neg (by rw [hu, F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 6 (by decide)])
    · exact lp_neg (by rw [hu, F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)])
    · refine lp_of_nonneg_pos ?_ ?_
      · rw [hu, F.inner_sub]; linarith
      · rw [inner_neg_right, F.inner_sub, F.zero 6 2 (by decide)]
        linarith [F.neg 6 1 (by decide)]
  · have L01 : LexLt3 (⟪x 0, u⟫, ⟪x 0, -(x 2 - x 1)⟫, ⟪x 0, u⟫) (⟪x 1, u⟫, ⟪x 1, -(x 2 - x 1)⟫, ⟪x 1, u⟫) :=
      Or.inl (by show 0 < ⟪x 1, u⟫ - ⟪x 0, u⟫; rw [← inner_sub_left]; exact d01)
    have L12 : LexLt3 (⟪x 1, u⟫, ⟪x 1, -(x 2 - x 1)⟫, ⟪x 1, u⟫) (⟪x 2, u⟫, ⟪x 2, -(x 2 - x 1)⟫, ⟪x 2, u⟫) :=
      Or.inl (by show 0 < ⟪x 2, u⟫ - ⟪x 1, u⟫; rw [← inner_sub_left, hu]; exact hik)
    have L23 : LexLt3 (⟪x 2, u⟫, ⟪x 2, -(x 2 - x 1)⟫, ⟪x 2, u⟫) (⟪x 3, u⟫, ⟪x 3, -(x 2 - x 1)⟫, ⟪x 3, u⟫) := by
      refine lp_of_nonneg_pos ?_ ?_
      · show 0 ≤ ⟪x 3, u⟫ - ⟪x 2, u⟫; rw [← inner_sub_left, hu]; exact d23
      · show 0 < ⟪x 3, -(x 2 - x 1)⟫ - ⟪x 2, -(x 2 - x 1)⟫; rw [← inner_sub_left]; exact d23'
    exact HeadAltitude.robUniLex5 _ L12 L23 (lexLt3_trans_a34 L01 L12) (Or.inl L01)

/-! ## (1b) the P-view closer at `q = 1` -/

private theorem nP_eq34 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (w : ℝ) :
    ⟪F.N t, (x 0 - x 1) + w • (x 6 - x 1)⟫ =
      (F.f t (x 0) - F.f t (x 1)) + w * (F.f t (x 6) - F.f t (x 1)) := by
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

private theorem nB_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h : ℝ) :
    ⟪F.N t, (x 2 - x 1) - h • (x 6 - x 1)⟫ =
      (F.f t (x 2) - F.f t (x 1)) - h * (F.f t (x 6) - F.f t (x 1)) := by
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

def rimP6a : ZMod 5 → Fin 7 := ![0, 6, 3, 2, 5]
def rimP4a : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
private theorem rimP6a_inj : Function.Injective rimP6a := by decide
private theorem rimP4a_inj : Function.Injective rimP4a := by decide
private theorem rimP6a_cyc : S0xCycUD s0x_S24 rimP6a {3, 4, 6, 8} {0, 1, 2, 5, 7} := by decide +kernel
private theorem rimP4a_cyc : S0xCycUD s0x_S24 rimP4a {3, 4, 6, 7, 8} {0, 1, 2, 5} := by decide +kernel

private theorem aux_P6 (A C : ℝ³) (w : ℝ) : ⟪C - A, A + w • C⟫ = w * ⟪C, C - A⟫ - ⟪A, A - C⟫ := by
  have c : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right, c]
  ring
private theorem aux_Yj (A C : ℝ³) (h : ⟪A, C⟫ ≤ 0) (hC : C ≠ 0) : 0 < ⟪C, C - A⟫ := by
  have c : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  have := real_inner_self_pos.2 hC
  simp only [inner_sub_right, c]; linarith
private theorem aux_CAB (A B C : ℝ³) (h : ℝ) : ⟪C - A, B - h • C⟫ = ⟪B, C - A⟫ - h * ⟪C, C - A⟫ := by
  have c : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  rw [real_inner_comm (C - A) B]
  simp only [inner_sub_right, real_inner_smul_right, inner_sub_left, c]
  ring
private theorem aux_pos4 {w a : ℝ} (hw : 0 < w) (ha : a < 0) : 0 < (0 - a) + w * (0 - a) := by nlinarith
private theorem aux_neg0 {w a : ℝ} (hw : 0 < w) (ha : a < 0) : (0 - 0) + w * (a - 0) < 0 := by nlinarith
private theorem aux_neg5 {w a : ℝ} (ha : a < 0) : (a - 0) + w * (0 - 0) < 0 := by nlinarith
private theorem aux_v3 (H P V : ℝ³) {w c : ℝ} (hw : 0 < w) (hc : 0 < c) (e : w • V = H + c • P)
    (hHP : 0 ≤ ⟪H, P⟫) (hP : P ≠ 0) : 0 < ⟪V, P⟫ := by
  have h2 := congrArg (fun v => ⟪v, P⟫) e
  simp only [real_inner_smul_left, inner_add_left] at h2
  have hPP := real_inner_self_pos.2 hP
  by_contra hcn; push Not at hcn
  nlinarith [mul_nonneg hw.le (neg_nonneg.2 hcn), mul_pos hc hPP]
private theorem aux_HP (R P H : ℝ³) {p : ℝ} (hp : 0 < p) (e : R = p • P) (h : 0 ≤ ⟪R, H⟫) : 0 ≤ ⟪H, P⟫ := by
  rw [e, real_inner_smul_left] at h
  rw [real_inner_comm]
  by_contra hc; push Not at hc; nlinarith [mul_pos hp (neg_pos.2 hc)]
theorem aux_NP0 (R P N : ℝ³) {p : ℝ} (hp : 0 < p) (e : R = p • P) (h1 : ⟪R, N⟫ ≤ 0) (h2 : 0 ≤ ⟪N, P⟫) :
    ⟪N, P⟫ = 0 := by
  rw [e, real_inner_smul_left, real_inner_comm] at h1
  by_contra hc
  have : 0 < ⟪N, P⟫ := lt_of_le_of_ne h2 (Ne.symm hc)
  nlinarith [mul_pos hp this]

set_option maxHeartbeats 1000000 in
/-- **1b.**  At `q = 1`, `e <= 1`, `z6 > 0` the common crown is contradictory: `Gen.LexAny`.
`r = w p`, `P = (x0 - x1) + w (x6 - x1)`; `hNP` is `N.P >= 0`, `hb32`, `hb62` are `b3 <= b2`, `b6 <= b2`
(`N = x5 - x0`), `hz6` is `z6 > 0`, `hn2P` is `n2(P) < 0` (`w m > 1`), `hl` is `n4(B) < 0` (`l > 0`). -/
theorem pview_q1 (F : S0xFac 9 s0x_S24 x) {p w d e f : ℝ}
    (hO : OB1 x) (hinj : Function.Injective x) (hw : 0 < w) (hp : 0 < p) (hr : 1 < w * p)
    (hx3 : x 3 - x 1 = p • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (w * p) • (x 6 - x 1))
    (hx5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (he : e ≤ 1) (hrd : p * f < w * p * d)
    (hRH : 0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + w • (x 2 - x 1)⟫)
    (hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ w * ⟪x 6 - x 1, x 6 - x 0⟫)
    (hNP : 0 ≤ ⟪x 5 - x 0, (x 0 - x 1) + w • (x 6 - x 1)⟫)
    (hb32 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫)
    (hb62 : ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫)
    (hz6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫)
    (hn2P : ⟪F.N 2, (x 0 - x 1) + w • (x 6 - x 1)⟫ < 0) (hl : F.f 4 (x 2) < F.f 4 (x 1)) :
    Gen.LexAny F := by
  have hR1 : 0 < w * p := lt_trans one_pos hr
  have eC : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hRP : x 3 - x 2 = p • ((x 0 - x 1) + w • (x 6 - x 1)) := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hx3]; module
  -- facet-6 data
  have hf6 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have hf63 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have hf65 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have hf61 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have E3 := congrArg (fun v => ⟪F.N 6, v⟫) hx3
  have E5 := congrArg (fun v => ⟪F.N 6, v⟫) hx5
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at E3 E5
  have hα : F.f 6 (x 0) - F.f 6 (x 1) = -w * (F.f 6 (x 6) - F.f 6 (x 1)) := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [E3, hf63, hf6]
  have hγ : F.f 6 (x 6) - F.f 6 (x 1) ≤ 0 := by
    by_contra hc
    push Not at hc
    have hprod : (F.f 6 (x 6) - F.f 6 (x 1)) * (w * p * d - p * f) = -p * (1 - e) * (-F.f 6 (x 1)) := by
      rw [hf65, hf6] at E5
      linear_combination p * E5 + (p * d) * hα
    linarith only [hprod, mul_pos hc (sub_pos.2 hrd), mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 he)) (neg_nonneg.2 hf61.le)]
  have hK : F.f 6 (x 6) ≤ F.f 6 (x 0) := by
    linarith only [hα, hγ, mul_nonpos_of_nonneg_of_nonpos hw.le hγ]
  -- case `i > k`: the 1a cut
  by_cases hik : 0 < ⟪x 2 - x 1, x 6 - x 0⟫
  · refine ca_cut F hO hinj hw hp hR1 le_rfl (by ring) hx3 hRH hcap hK hl hik |> fun h => ?_
    exact h
  push Not at hik
  -- common facts
  have hRP' : ∀ t, p * ⟪F.N t, (x 0 - x 1) + w • (x 6 - x 1)⟫ = F.f t (x 3) - F.f t (x 2) := by
    intro t; rw [← real_inner_smul_right, ← hRP, F.inner_sub]
  have n3P : 0 < ⟪F.N 3, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by
    have := hRP' 3; rw [F.zero 3 3 (by decide)] at this
    have h2 := F.neg 3 2 (by decide)
    by_contra hc; push Not at hc; linarith [mul_nonneg hp.le (neg_nonneg.2 hc)]
  have n8P : 0 < ⟪F.N 8, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by
    have := hRP' 8; rw [F.zero 8 3 (by decide)] at this
    have h2 := F.neg 8 2 (by decide)
    by_contra hc; push Not at hc; linarith [mul_nonneg hp.le (neg_nonneg.2 hc)]
  have n6P : ⟪F.N 6, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0 := by
    have := hRP' 6; rw [hf63, hf6] at this
    rcases mul_eq_zero.1 (by linarith : p * ⟪F.N 6, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0) with h | h
    · exact absurd h hp.ne'
    · exact h
  have n7P : ⟪F.N 7, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0 := by
    have := hRP' 7; rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide)] at this
    rcases mul_eq_zero.1 (by linarith : p * ⟪F.N 7, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0) with h | h
    · exact absurd h hp.ne'
    · exact h
  have n1P : ⟪F.N 1, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0 := by
    rw [nP_eq34, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  have n4P : 0 < ⟪F.N 4, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by
    rw [nP_eq34, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    exact aux_pos4 hw (F.neg 4 1 (by decide))
  have n0P : ⟪F.N 0, (x 0 - x 1) + w • (x 6 - x 1)⟫ < 0 := by
    rw [nP_eq34, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    exact aux_neg0 hw (F.neg 0 6 (by decide))
  have n5P : ⟪F.N 5, (x 0 - x 1) + w • (x 6 - x 1)⟫ < 0 := by
    rw [nP_eq34, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    exact aux_neg5 (F.neg 5 0 (by decide))
  -- tilt `B - h C` facet values
  have b6 : ∀ h : ℝ, 0 < h → 0 < ⟪F.N 6, (x 2 - x 1) - h • (x 6 - x 1)⟫ := by
    intro h hh; rw [nB_eq, hf6]; linarith [mul_nonneg hh.le (neg_nonneg.2 hγ)]
  have b7 : ∀ h : ℝ, ⟪F.N 7, (x 2 - x 1) - h • (x 6 - x 1)⟫ = (-F.f 7 (x 1)) * (1 - h) := by
    intro h; rw [nB_eq, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have b1 : ∀ h : ℝ, ⟪F.N 1, (x 2 - x 1) - h • (x 6 - x 1)⟫ < 0 := by
    intro h; rw [nB_eq, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have f71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  -- depth data
  have e32 : x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) := by abel
  have hNP0 : ⟪x 5 - x 0, (x 0 - x 1) + w • (x 6 - x 1)⟫ = 0 := by
    have h1 : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by rw [e32, inner_sub_left]; linarith
    exact aux_NP0 _ _ _ hp hRP h1 hNP
  have hzBC : ⟪x 6 - x 1, x 5 - x 0⟫ ≤ ⟪x 2 - x 1, x 5 - x 0⟫ := by
    have e1 : (x 6 - x 1) - (x 2 - x 1) = (x 6 - x 0) - (x 2 - x 0) := by abel
    have := congrArg (fun v => ⟪v, x 5 - x 0⟫) e1
    simp only [inner_sub_left] at this hb62 ⊢; linarith
  have hNB : ∀ h : ℝ, ⟪x 5 - x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫ =
      ⟪x 2 - x 1, x 5 - x 0⟫ - h * ⟪x 6 - x 1, x 5 - x 0⟫ := by
    intro h; rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 2 - x 1),
      real_inner_comm (x 5 - x 0) (x 6 - x 1)]
  have cAC : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hvP6 : ⟪x 6 - x 0, (x 0 - x 1) + w • (x 6 - x 1)⟫ =
      w * ⟪x 6 - x 1, x 6 - x 0⟫ - ⟪x 0 - x 1, x 0 - x 6⟫ := by
    have e0A : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [eC, e0A]; exact aux_P6 _ _ w
  have hvP6' : 0 ≤ ⟪x 6 - x 0, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by rw [hvP6]; linarith
  have hHP := aux_HP _ _ _ hp hRP hRH
  have hP0 : (x 0 - x 1) + w • (x 6 - x 1) ≠ 0 := by
    intro h
    have : x 3 - x 2 = 0 := by rw [hRP, h]; simp
    exact absurd (hinj (sub_eq_zero.1 this)) (by decide)
  have hv3 : 0 < ⟪x 3 - x 6, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by
    have e : w • (x 3 - x 6) = ((x 0 - x 1) + w • (x 2 - x 1)) + (w * p - 1) • ((x 0 - x 1) + w • (x 6 - x 1)) := by
      have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
      rw [this, hx3]; module
    exact aux_v3 _ _ _ hw (sub_pos.2 hr) e hHP hP0
  have hYj : 0 < ⟪x 6 - x 1, x 6 - x 0⟫ := by
    rw [eC]; exact aux_Yj _ _ hO.2.1 (sub_ne_zero.2 (fun h => absurd (hinj h) (by decide)))
  have hzC := hz6
  have hv6 := hvP6'
  have hvPe : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 0⟫ := rfl
  have e50 : x 0 - x 5 = -(x 5 - x 0) := by abel
  have e60 : x 0 - x 6 = -(x 6 - x 0) := by abel
  have hik' : ⟪x 2 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ ≤ 0 := by rw [← eC]; exact hik
  have hYj' : 0 < ⟪x 6 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ := by rw [← eC]; exact hYj
  have hCAB : ∀ h : ℝ, ⟪x 6 - x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫ =
      ⟪x 2 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ - h * ⟪x 6 - x 1, (x 6 - x 1) - (x 0 - x 1)⟫ := by
    intro h; rw [eC]; exact aux_CAB _ _ _ h
  generalize hPd : (x 0 - x 1) + w • (x 6 - x 1) = P at n3P n8P n6P n7P n1P n4P n0P n5P hn2P hNP0 hv6 hv3
  rcases hv6.lt_or_eq with hpos | hz
  · -- case A: `6 > 0` strictly, tilt `B - h C` with `h = 2 + zB / zC`
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2 + ⟪x 2 - x 1, x 5 - x 0⟫ / ⟪x 6 - x 1, x 5 - x 0⟫ := ⟨_, rfl⟩
    have hq : 1 ≤ ⟪x 2 - x 1, x 5 - x 0⟫ / ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [le_div_iff₀ hz6]; linarith
    have hh1 : 1 < h := by rw [hh]; linarith
    have hh0 : 0 < h := by linarith
    have hB5 : ⟪x 5 - x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫ = -2 * ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [hNB, hh]; field_simp; ring
    refine ⟨5, inferInstance, rimP6a, {3, 4, 6, 8}, {0, 1, 2, 5, 7}, P, (x 2 - x 1) - h • (x 6 - x 1), P,
      by norm_num, rimP6a_inj, rimP6a_cyc, ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact lp_pos n3P
      · exact lp_pos n4P
      · exact lp_tie n6P (b6 h hh0)
      · exact lp_pos n8P
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact lp_neg n0P
      · exact lp_tie (by rw [n1P, neg_zero]) (neg_pos.2 (b1 h))
      · exact lp_neg hn2P
      · exact lp_neg n5P
      · exact lp_tie (by rw [n7P, neg_zero]) (by rw [b7]; linarith only [mul_pos (neg_pos.2 f71) (sub_pos.2 hh1)])
    · have d05P : ⟪x 0, P⟫ - ⟪x 5, P⟫ = 0 := by
        rw [← inner_sub_left, e50, inner_neg_left, hNP0, neg_zero]
      have d05B : 0 < ⟪x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫ - ⟪x 5, (x 2 - x 1) - h • (x 6 - x 1)⟫ := by
        rw [← inner_sub_left, e50, inner_neg_left, hB5]; linarith
      have L40 : LexLt3 (⟪x 5, P⟫, ⟪x 5, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 5, P⟫)
          (⟪x 0, P⟫, ⟪x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 0, P⟫) := lp_tie d05P d05B
      have L01 : LexLt3 (⟪x 0, P⟫, ⟪x 0, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 0, P⟫)
          (⟪x 6, P⟫, ⟪x 6, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 6, P⟫) :=
        Or.inl (by show 0 < ⟪x 6, P⟫ - ⟪x 0, P⟫; rw [← inner_sub_left]; exact hpos)
      have L12 : LexLt3 (⟪x 6, P⟫, ⟪x 6, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 6, P⟫)
          (⟪x 3, P⟫, ⟪x 3, (x 2 - x 1) - h • (x 6 - x 1)⟫, ⟪x 3, P⟫) :=
        Or.inl (by show 0 < ⟪x 3, P⟫ - ⟪x 6, P⟫; rw [← inner_sub_left]; exact hv3)
      exact T24.ViewGen.robUniLex_of_cnf _ [[(4, 0)], [(0, 1)], [(1, 2)]] ⟨L40, L01, L12⟩ (by decide)
  · -- case B: `6 = 0` in depth, tilt `B - h C` with `h = 1/2`
    have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
    have hz' : ⟪x 0, P⟫ - ⟪x 6, P⟫ = 0 := by
      rw [← inner_sub_left, e60, inner_neg_left, ← hz, neg_zero]
    have d06B : 0 < ⟪x 0, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫ - ⟪x 6, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫ := by
      rw [← inner_sub_left, e60, inner_neg_left, hCAB]; linarith only [hik', mul_pos hh0 hYj']
    have d05P : ⟪x 5, P⟫ - ⟪x 0, P⟫ = 0 := by rw [← inner_sub_left, hNP0]
    have d05B : 0 < ⟪x 5, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫ - ⟪x 0, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫ := by
      rw [← inner_sub_left, hNB]; linarith
    refine ⟨4, inferInstance, rimP4a, {3, 4, 6, 7, 8}, {0, 1, 2, 5}, P, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1), P,
      by norm_num, rimP4a_inj, rimP4a_cyc, ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact lp_pos n3P
      · exact lp_pos n4P
      · exact lp_tie n6P (b6 _ hh0)
      · exact lp_tie n7P (by rw [b7]; linarith only [mul_pos (neg_pos.2 f71) (show (0:ℝ) < 1 - 1 / 2 by norm_num)])
      · exact lp_pos n8P
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact lp_neg n0P
      · exact lp_tie (by rw [n1P, neg_zero]) (neg_pos.2 (b1 _))
      · exact lp_neg hn2P
      · exact lp_neg n5P
    · have L10 : LexLt3 (⟪x 6, P⟫, ⟪x 6, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫, ⟪x 6, P⟫)
          (⟪x 0, P⟫, ⟪x 0, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫, ⟪x 0, P⟫) := lp_tie hz' d06B
      have L03 : LexLt3 (⟪x 0, P⟫, ⟪x 0, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫, ⟪x 0, P⟫)
          (⟪x 5, P⟫, ⟪x 5, (x 2 - x 1) - (1 / 2 : ℝ) • (x 6 - x 1)⟫, ⟪x 5, P⟫) := lp_tie d05P d05B
      exact T24.ViewGen.robUniLex_of_cnf _ [[(1, 0)], [(0, 3)]] ⟨L10, L03⟩ (by decide)

end Minimality.A34
