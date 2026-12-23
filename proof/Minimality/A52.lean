module

public import Minimality.A48
public import Minimality.A48b
public import Minimality.A43
public import Minimality.B17S5

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT Minimality.A41f
open Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge Minimality.A48

/-! # Astra A52: the parallel-edge stratum `ParRes` is empty

On `PgCtx` with `x4 - x5 = lam (x6 - x2)`, `lam > 0`: the common metric data (sec. 1), the two
unimodal views along `J = x6 - x2` (sec. 2) and the two splits at corner 3 (sec. 3). -/

namespace Minimality.A52

variable {x : Fin 7 → ℝ³}

/-! ## pure lemmas -/

/-- strict Cauchy-Schwarz from a functional vanishing on `J` but not on `y`. -/
theorem cs_strict (y J Q : ℝ³) (hJ : 0 < ⟪J, J⟫) (hQJ : ⟪Q, J⟫ = 0) (hQy : ⟪Q, y⟫ ≠ 0) :
    ⟪y, J⟫ ^ 2 < ⟪y, y⟫ * ⟪J, J⟫ := by
  have hQY : ⟪Q, ⟪J, J⟫ • y - ⟪y, J⟫ • J⟫ = ⟪J, J⟫ * ⟪Q, y⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hQJ]; ring
  have hY0 : ⟪J, J⟫ • y - ⟪y, J⟫ • J ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hQY
    rcases mul_eq_zero.1 hQY.symm with h1 | h1
    · linarith
    · exact hQy h1
  have hpos := real_inner_self_pos.2 hY0
  have hexp : ⟪⟪J, J⟫ • y - ⟪y, J⟫ • J, ⟪J, J⟫ • y - ⟪y, J⟫ • J⟫ =
      ⟪J, J⟫ * (⟪y, y⟫ * ⟪J, J⟫ - ⟪y, J⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm J y]; ring
  rw [hexp] at hpos
  have := pos_of_mul_pos_right hpos hJ.le
  linarith

/-- sec. 1 / 1a, the scalar core: `m = z0 > 0`, `m < lam L`, `z2 <= 0`, `k = h m <= lam L`,
`z4 < z6` and `y.N L = -m y.J`. -/
private theorem core {L m yJ yN nn S s lam h n8J n8N : ℝ} (hL : 0 < L) (hS : 0 < S) (hs : 0 < s)
    (hlam : 0 < lam) (hh : 0 < h)
    (ZJ : (S + h) * m = s * lam * L) (Zy : (S + h) * yN + s * lam * yJ = 0)
    (ZN : s * lam * m < (S + h) * nn) (MN : nn ≤ lam * m) (DN : yN < (1 - lam) * m) (yN0 : 0 ≤ yN)
    (h8 : 0 ≤ lam * n8J + h * n8N) (e8 : S * n8N + s * lam * n8J = lam * n8J) (h8J : 0 < n8J) :
    0 < m ∧ m < lam * L ∧ yJ ≤ 0 ∧ h * m ≤ lam * L ∧ lam * L < L + yJ ∧ yN * L = -m * yJ := by
  have hSh : 0 < S + h := by linarith
  have hsl : 0 < s * lam := mul_pos hs hlam
  have hm : 0 < m := by
    have : 0 < (S + h) * m := by rw [ZJ]; exact mul_pos hsl hL
    exact pos_of_mul_pos_right this hSh.le
  have e2 : (S + h) * (nn * L - m ^ 2) = L * ((S + h) * nn - s * lam * m) := by
    linear_combination (-m) * ZJ
  have hcs : 0 < nn * L - m ^ 2 :=
    pos_of_mul_pos_right (by rw [e2]; exact mul_pos hL (by linarith)) hSh.le
  have hmL : m < lam * L := by
    have h1 : nn * L ≤ lam * m * L := mul_le_mul_of_nonneg_right MN hL.le
    nlinarith only [ZN, hS, MN, hlam, ZJ, hh, hsl]
  have hyJ : yJ ≤ 0 := by
    by_contra hc; push Not at hc
    linarith only [mul_pos hsl hc, mul_nonneg hSh.le yN0, Zy, hsl, hc, hSh, yN0]
  have e3 : S * (lam * n8J + h * n8N) = lam * n8J * (S + h - h * s) := by
    linear_combination h * e8
  have hX : 0 ≤ S + h - h * s :=
    (mul_nonneg_iff_of_pos_left (mul_pos hlam h8J)).1 (by rw [← e3]; exact mul_nonneg hS.le h8)
  have hkL : h * m ≤ lam * L := by
    by_contra hc; push Not at hc
    have h1 := mul_lt_mul_of_pos_left hc hs
    linarith only [mul_nonneg hX hm.le, ZJ, h1, hX, hm]
  have e4 : (S + h) * (yN * L + m * yJ) = 0 := by linear_combination L * Zy + yJ * ZJ
  have hyNL : yN * L = -m * yJ := by
    rcases mul_eq_zero.1 e4 with h1 | h1
    · linarith
    · linarith
  have h64 : lam * L < L + yJ := by
    have h1 := mul_lt_mul_of_pos_right DN hL
    have h2 : 0 < m * ((1 - lam) * L + yJ) := by linarith only [hyNL, h1]
    have := pos_of_mul_pos_right h2 hm.le
    linarith
  exact ⟨hm, hmL, hyJ, hkL, h64, hyNL⟩

/-- sec. 2a: the tie `k = lam L` (`x3 - x4` is a positive multiple of `Z`). -/
theorem tieK {L m yJ yN nn S s lam h : ℝ} (hS : 0 < S) (hs : 0 < s) (hm : 0 < m) (hh : 0 < h)
    (ZJ : (S + h) * m = s * lam * L) (Zy : (S + h) * yN + s * lam * yJ = 0)
    (ZN : s * lam * m < (S + h) * nn) (hk : h * m = lam * L) :
    S * yN + s * lam * yJ - lam * yJ = 0 ∧ 0 < S * nn - s * lam * m + lam * m := by
  have e0 : (S + h - s * h) * m = 0 := by linear_combination ZJ - s * hk
  have e' : S + h - s * h = 0 := (mul_eq_zero.1 e0).resolve_right hm.ne'
  have e2 : s * (lam * yJ + h * yN) = 0 := by linear_combination Zy - yN * e'
  have e2' : lam * yJ + h * yN = 0 := (mul_eq_zero.1 e2).resolve_left hs.ne'
  refine ⟨by linear_combination Zy - e2', ?_⟩
  have hid : (S + h) * (S * nn - s * lam * m + lam * m) =
      S * ((S + h) * nn - s * lam * m) + lam * m * (S + h - s * h) := by ring
  rw [e', mul_zero, add_zero] at hid
  have : 0 < (S + h) * (S * nn - s * lam * m + lam * m) := by
    rw [hid]; exact mul_pos hS (by linarith)
  exact pos_of_mul_pos_right this (by linarith)

/-- sec. 3c: the comparison `(x3 - x1).y < 0` at the simultaneous tie. -/
theorem tieM {L m yJ yN yy p r a : ℝ} (hL : 0 < L) (hp : 0 < p) (hr : 0 < r) (hcs : yJ ^ 2 < yy * L)
    (e1 : yN * L = -m * yJ) (eJ : (1 + r) * (m - yJ) = r * L)
    (ey : (p + r) * a = -(1 + r) * yN - (1 + r) * yy - r * yJ) : a < 0 := by
  have hid : (p + r) * a * L = -(1 + r) * (yy * L - yJ ^ 2) := by
    linear_combination L * ey - (1 + r) * e1 + yJ * eJ
  by_contra hc; push Not at hc
  have h1 := mul_nonneg (mul_nonneg (add_pos hp hr).le hc) hL.le
  linarith only [mul_pos (by linarith : (0 : ℝ) < 1 + r) (by linarith : 0 < yy * L - yJ ^ 2),
    hr, hcs, hid, h1]

/-! ## facet signs -/

section fac
variable (F : S0xFac 9 s0x_S24 x)

theorem fz (t : Fin 9) (a b : Fin 7) (ha : a ∈ s0x_S24 t) (hb : b ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ = 0 := by
  rw [F.inner_sub, F.zero t a ha, F.zero t b hb]; ring

theorem fp (t : Fin 9) (a b : Fin 7) (ha : a ∈ s0x_S24 t) (hb : b ∉ s0x_S24 t) :
    0 < ⟪F.N t, x a - x b⟫ := by
  rw [F.inner_sub, F.zero t a ha]; linarith [F.neg t b hb]

theorem fn (t : Fin 9) (a b : Fin 7) (ha : a ∉ s0x_S24 t) (hb : b ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ < 0 := by
  rw [F.inner_sub, F.zero t b hb]; linarith [F.neg t a ha]

end fac

/-! ## cycles -/

def cP : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def cM : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def c5263 : ZMod 4 → Fin 7 := ![5, 2, 6, 3]
def c12 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 0]
def c16 : ZMod 5 → Fin 7 := ![1, 6, 3, 5, 0]
def patP : Fin 9 → Bool := fun t => decide (t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8)
def patM : Fin 9 → Bool := fun t => decide (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 8)

private theorem cP_inj : Function.Injective cP := by decide
private theorem cM_inj : Function.Injective cM := by decide
theorem c5263_inj : Function.Injective c5263 := by decide
private theorem c12_inj : Function.Injective c12 := by decide
private theorem c16_inj : Function.Injective c16 := by decide
private theorem cP_cyc : S0xCycUD s0x_S24 cP {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide +kernel
private theorem cM_cyc : S0xCycUD s0x_S24 cM {1, 3, 4, 8} {0, 2, 5, 6, 7} := by decide +kernel
theorem c5263_cyc : S0xCycUD s0x_S24 c5263 {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide +kernel
private theorem c12_ok : S0xCycOK s0x_S24 c12 patP := by unfold S0xCycOK; decide
private theorem c16_ok : S0xCycOK s0x_S24 c16 patM := by unfold S0xCycOK; decide

private theorem rows_cF : ∀ i j : Fin 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide

theorem rows_c : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rows_cF

/-! ## small adapters -/

theorem llG {b d e : ℝ³} {v w : Fin 7}
    (h : 0 < ⟪x w - x v, b⟫ ∨ (⟪x w - x v, b⟫ = 0 ∧
      (0 < ⟪x w - x v, d⟫ ∨ (⟪x w - x v, d⟫ = 0 ∧ 0 < ⟪x w - x v, e⟫)))) : LL x b d e v w := by
  simp only [inner_sub_left] at h
  exact h

private theorem dr_pos {dep J d1 d2 : ℝ³} (h : 0 < ⟪dep, J⟫) :
    LexPos3 (1 * ⟪dep, J⟫) (1 * ⟪dep, d1⟫) (1 * ⟪dep, d2⟫) := Or.inl (by linarith)

private theorem dr_neg {dep J d1 d2 : ℝ³} (h : ⟪dep, J⟫ < 0) :
    LexPos3 ((-1) * ⟪dep, J⟫) ((-1) * ⟪dep, d1⟫) ((-1) * ⟪dep, d2⟫) := Or.inl (by linarith)

private theorem dr_t1 {dep J d1 d2 : ℝ³} (h0 : ⟪dep, J⟫ = 0) (h1 : 0 < ⟪dep, d1⟫) :
    LexPos3 (1 * ⟪dep, J⟫) (1 * ⟪dep, d1⟫) (1 * ⟪dep, d2⟫) :=
  Or.inr ⟨by rw [h0]; ring, Or.inl (by linarith)⟩

private theorem dr_t2 {dep J d1 d2 : ℝ³} (h0 : ⟪dep, J⟫ = 0) (h1 : ⟪dep, d1⟫ = 0) (h2 : 0 < ⟪dep, d2⟫) :
    LexPos3 (1 * ⟪dep, J⟫) (1 * ⟪dep, d1⟫) (1 * ⟪dep, d2⟫) :=
  Or.inr ⟨by rw [h0]; ring, Or.inr ⟨by rw [h1]; ring, by linarith⟩⟩

private theorem rowH (F : S0xFac 9 s0x_S24 x) {J d1 d2 dep E T : ℝ³} {s0 s : ℝ} (zNp : ⟪J, F.N 5⟫ = 0)
    (z3 : ⟪J, F.N 3⟫ = 0) (zz : 0 < ⟪J, J⟫)
    (h1 : LexPos3 (s * ⟪dep, J⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫)) (hT5 : ⟪F.N 5, T⟫ = 0)
    (hc : 0 < s0 * s * (⟪F.N 5, E⟫ * ⟪F.N 3, T⟫)) :
    RowOK48 J d1 d2 (s0 * Minimality.det3 J (F.N 5) (F.N 3)) dep E T := by
  refine rowOK_first zNp z3 zz s0 s h1 ?_
  have e1 : ⟪E, F.N 5⟫ = ⟪F.N 5, E⟫ := real_inner_comm _ _
  have e2 : ⟪T, F.N 3⟫ = ⟪F.N 3, T⟫ := real_inner_comm _ _
  have e3 : ⟪T, F.N 5⟫ = 0 := by rw [real_inner_comm]; exact hT5
  rw [e1, e2, e3, mul_zero, sub_zero]; exact hc

private theorem facP (F : S0xFac 9 s0x_S24 x) {b d1 d2 : ℝ³} (h0 : ⟪F.N 0, b⟫ < 0) (h1 : 0 < ⟪F.N 1, b⟫)
    (h2 : ⟪F.N 2, b⟫ < 0) (h3 : ⟪F.N 3, b⟫ = 0) (h3' : ⟪F.N 3, d1⟫ < 0) (h4 : 0 < ⟪F.N 4, b⟫)
    (h5 : ⟪F.N 5, b⟫ = 0) (h5' : 0 < ⟪F.N 5, d1⟫) (h6 : ⟪F.N 6, b⟫ < 0) (h7 : ⟪F.N 7, b⟫ = 0)
    (h7' : 0 < ⟪F.N 7, d1⟫) (h8 : 0 < ⟪F.N 8, b⟫) :
    ∀ t : Fin 9, LexPos3 (if patP t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
      (if patP t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
      (if patP t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  intro t
  fin_cases t
  · exact Or.inl (by simp [patP]; linarith)
  · exact Or.inl (by simp [patP]; linarith)
  · exact Or.inl (by simp [patP]; linarith)
  · exact Or.inr ⟨by simp [patP, h3], Or.inl (by simp [patP]; linarith)⟩
  · exact Or.inl (by simp [patP]; linarith)
  · exact Or.inr ⟨by simp [patP, h5], Or.inl (by simp [patP]; linarith)⟩
  · exact Or.inl (by simp [patP]; linarith)
  · exact Or.inr ⟨by simp [patP, h7], Or.inl (by simp [patP]; linarith)⟩
  · exact Or.inl (by simp [patP]; linarith)

private theorem facM (F : S0xFac 9 s0x_S24 x) {b d1 d2 : ℝ³} (h0 : ⟪F.N 0, b⟫ < 0) (h1 : 0 < ⟪F.N 1, b⟫)
    (h2 : ⟪F.N 2, b⟫ < 0) (h3 : ⟪F.N 3, b⟫ = 0) (h3' : 0 < ⟪F.N 3, d1⟫) (h4 : 0 < ⟪F.N 4, b⟫)
    (h5 : ⟪F.N 5, b⟫ = 0) (h5' : ⟪F.N 5, d1⟫ < 0) (h6 : ⟪F.N 6, b⟫ < 0) (h7 : ⟪F.N 7, b⟫ = 0)
    (h7' : ⟪F.N 7, d1⟫ < 0) (h8 : 0 < ⟪F.N 8, b⟫) :
    ∀ t : Fin 9, LexPos3 (if patM t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
      (if patM t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
      (if patM t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  intro t
  fin_cases t
  · exact Or.inl (by simp [patM]; linarith)
  · exact Or.inl (by simp [patM]; linarith)
  · exact Or.inl (by simp [patM]; linarith)
  · exact Or.inr ⟨by simp [patM, h3], Or.inl (by simp [patM]; linarith)⟩
  · exact Or.inl (by simp [patM]; linarith)
  · exact Or.inr ⟨by simp [patM, h5], Or.inl (by simp [patM]; linarith)⟩
  · exact Or.inl (by simp [patM]; linarith)
  · exact Or.inr ⟨by simp [patM, h7], Or.inl (by simp [patM]; linarith)⟩
  · exact Or.inl (by simp [patM]; linarith)

/-! ## sec. 1: the vector form of `x3 - x5` and the signs (2) -/

private theorem e3_of (F : S0xFac 9 s0x_S24 x) {s t lam : ℝ} (C : PgCtx x F s t)
    (e4 : x 4 - x 5 = lam • (x 6 - x 2)) :
    x 3 - x 5 = (s + t - 1) • (x 5 - x 0) + (s * lam) • (x 6 - x 2) := by
  rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 C.hF,
    show x 4 - x 0 = (x 4 - x 5) + (x 5 - x 0) by abel, e4]
  module

private theorem n5facts (F : S0xFac 9 s0x_S24 x) {s t lam : ℝ} (C : PgCtx x F s t)
    (e4 : x 4 - x 5 = lam • (x 6 - x 2)) :
    ⟪F.N 5, x 5 - x 0⟫ < 0 ∧ ⟪F.N 5, x 3 - x 5⟫ < 0 := by
  have hs := h38_hs C.hF
  have ht1 := C.ht1
  have hS : 0 < s + t - 1 := by linarith
  have h5J : ⟪F.N 5, x 6 - x 2⟫ = 0 := fz F 5 6 2 (by decide) (by decide)
  have hu : ⟪F.N 5, x 3 - x 5⟫ = (s + t - 1) * ⟪F.N 5, x 5 - x 0⟫ := by
    rw [e3_of F C e4, inner_add_right, real_inner_smul_right, real_inner_smul_right, h5J]; ring
  have hN5 := C.hN5
  rcases C.hstr with h | h
  · refine ⟨?_, h⟩
    rw [hu] at h
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hS.le hc, h, hS, hc]
  · exact ⟨h, by rw [hu]; nlinarith [mul_pos hS (neg_pos.2 h)]⟩

/-- the Orth235 closing view `(Z, x6 - x5, 0)`, rim `5 2 6 3`, up set `{6, 7}`. -/
theorem n8_closer (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) {Z : ℝ³} (hS : SweepSigns F Z)
    (h8 : ⟪F.N 8, Z⟫ < 0) (hyZ : ⟪x 2 - x 5, Z⟫ = 0) (hJZ : ⟪x 6 - x 2, Z⟫ = 0)
    (huZ : 0 < ⟪x 3 - x 5, Z⟫) (hy : 0 < ⟪x 2 - x 5, x 6 - x 5⟫) (hJ : 0 < ⟪x 6 - x 2, x 6 - x 5⟫) :
    False := by
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  have h36 := fn F 3 6 5 (by decide) (by decide)
  have h63 : 0 < ⟪x 3 - x 6, Z⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 5) - (x 2 - x 5) - (x 6 - x 2) by abel, inner_sub_left,
      inner_sub_left]
    linarith
  apply hL
  refine gen_closer F c5263 (by norm_num) c5263_inj _ _ c5263_cyc Z (x 6 - x 5) 0 ?_ ?_
    [(0, 1), (1, 2), (2, 3), (0, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl s6
    · exact Or.inl s7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by rw [s3, neg_zero], Or.inl (by linarith)⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact llG (v := 5) (w := 2) (Or.inr ⟨hyZ, Or.inl hy⟩)
    · exact llG (v := 2) (w := 6) (Or.inr ⟨hJZ, Or.inl hJ⟩)
    · exact llG (v := 6) (w := 3) (Or.inl h63)
    · exact llG (v := 5) (w := 3) (Or.inl huZ)

/-- sec. 1, Orth235 branch (`y.N = 0`): `h = k/m` and the data (4). -/
theorem zdata_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {lam : ℝ} (hlam : 0 < lam)
    (e4 : x 4 - x 5 = lam • (x 6 - x 2)) (h0 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0) :
    ∃ h : ℝ, 0 < h ∧ ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 6 - x 2, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      0 ≤ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
      0 < ⟪x 4 - x 6, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
  have hF := C.hF
  have hs := h38_hs hF
  have ht1 := C.ht1
  have hS : 0 < s + t - 1 := by linarith
  have hOr := PgAsm.pgOrth x F s t C h0
  obtain ⟨yN, uN, yu⟩ := A43.orth_basic F hF hOr
  obtain ⟨-, -, hDN⟩ := A43.hdata F hF C.hO hOr
  have hyM : ⟪x 2 - x 5, x 4 - x 0⟫ = 0 := hOr.2.2.1
  have e3 := e3_of F C e4
  have inj := EdgeViewLink.inj_of_fac24 F
  have hJ0 : x 6 - x 2 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have hN0 : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have hy0 : x 2 - x 5 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have hu0 : x 3 - x 5 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have hL0 := real_inner_self_pos.2 hJ0
  have hnn0 := real_inner_self_pos.2 hN0
  have hyy0 := real_inner_self_pos.2 hy0
  have huu0 := real_inner_self_pos.2 hu0
  obtain ⟨h5N, -⟩ := n5facts F C e4
  have h5J : ⟪F.N 5, x 6 - x 2⟫ = 0 := fz F 5 6 2 (by decide) (by decide)
  have hcs := cs_strict (x 5 - x 0) (x 6 - x 2) (F.N 5) hL0 h5J h5N.ne
  obtain ⟨L, gL⟩ : ∃ v, ⟪x 6 - x 2, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  obtain ⟨NJ, gNJ⟩ : ∃ v, ⟪x 5 - x 0, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  have gJN : ⟪x 6 - x 2, x 5 - x 0⟫ = NJ := by rw [real_inner_comm]; exact gNJ
  obtain ⟨nn, gnn⟩ : ∃ v, ⟪x 5 - x 0, x 5 - x 0⟫ = v := ⟨_, rfl⟩
  obtain ⟨yJ, gyJ⟩ : ∃ v, ⟪x 2 - x 5, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  have gJy : ⟪x 6 - x 2, x 2 - x 5⟫ = yJ := by rw [real_inner_comm]; exact gyJ
  rw [gL] at hL0; rw [gnn] at hnn0; rw [gNJ, gnn, gL] at hcs
  have eM : x 4 - x 0 = lam • (x 6 - x 2) + (x 5 - x 0) := by rw [← e4]; abel
  have uN' : (s + t - 1) * nn + s * lam * NJ = 0 := by
    rw [e3] at uN
    simp only [inner_add_left, real_inner_smul_left, gnn, gJN] at uN
    linarith
  have hyJ : yJ = 0 := by
    rw [eM] at hyM
    simp only [inner_add_right, real_inner_smul_right, gyJ, yN] at hyM
    rcases mul_eq_zero.1 (show lam * yJ = 0 by linarith) with h1 | h1
    · linarith
    · exact h1
  have hm : 0 < -NJ := by
    apply pos_of_mul_pos_right (a := s * lam) _ (mul_pos hs hlam).le
    linarith only [uN', mul_pos hS hnn0]
  have hk : 0 < (s + t - 1) * NJ + s * lam * L := by
    have e : ((s + t - 1) * NJ + s * lam * L) * nn = s * lam * (nn * L - NJ ^ 2) := by
      linear_combination NJ * uN'
    have : 0 < ((s + t - 1) * NJ + s * lam * L) * nn := by
      rw [e]; exact mul_pos (mul_pos hs hlam) (by linarith)
    exact pos_of_mul_pos_left this hnn0.le
  set h := ((s + t - 1) * NJ + s * lam * L) / (-NJ) with hhdef
  have hh : 0 < h := div_pos hk hm
  have hhm : h * (-NJ) = (s + t - 1) * NJ + s * lam * L := div_mul_cancel₀ _ hm.ne'
  have hyZ : ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, yu, yN]; ring
  have hJZ : ⟪x 6 - x 2, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 := by
    rw [e3]
    simp only [inner_add_right, real_inner_smul_right, gJN, gL]
    linear_combination -1 * hhm
  have hNu : ⟪x 5 - x 0, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact uN
  have hNZ : 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    rw [inner_add_right, real_inner_smul_right, hNu, gnn, zero_add]; exact mul_pos hh hnn0
  have huZ : 0 < ⟪x 3 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    rw [inner_add_right, real_inner_smul_right, uN]; linarith
  have hy2 : 0 < ⟪x 2 - x 5, x 6 - x 5⟫ := by
    rw [show x 6 - x 5 = (x 2 - x 5) + (x 6 - x 2) by abel, inner_add_right, gyJ, hyJ]; linarith
  have hJ2 : 0 < ⟪x 6 - x 2, x 6 - x 5⟫ := by
    rw [show x 6 - x 5 = (x 2 - x 5) + (x 6 - x 2) by abel, inner_add_right, gJy, hyJ, gL]; linarith
  refine ⟨h, hh, hyZ, hJZ, hNZ, ?_, ?_, ?_, le_of_eq yN.symm⟩
  · by_contra h8; push Not at h8
    exact n8_closer F (h38_hnl hF) (sweepSigns_pge F C hh) h8 hyZ hJZ huZ hy2 hJ2
  · rw [eM]
    simp only [inner_add_left, real_inner_smul_left, gJN, gnn]
    apply nonpos_of_mul_nonpos_right (a := s) _ hs
    linarith only [uN', mul_nonneg (sub_nonneg.2 ht1) hnn0.le]
  · rw [real_inner_comm]; exact hDN

/-- sec. 1: the data (3), (4) on both branches. -/
private theorem zdata (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {lam : ℝ} (hlam : 0 < lam)
    (e4 : x 4 - x 5 = lam • (x 6 - x 2)) :
    ∃ h : ℝ, 0 < h ∧ ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 6 - x 2, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      0 ≤ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
      0 < ⟪x 4 - x 6, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := C.hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · have hS := PgTieP.sweepFacts_pge' PgAsm.pgYu F C hpos
    obtain ⟨h, hh, hN, -, hy, hT, -, h8, -⟩ := sweep_endpoint_h F (h38_hnl C.hF) hS
    refine ⟨h, hh, hy, ?_, hN, h8, (A48.mn_neg F C hpos).le, A48.dn_pos48 F C hpos, hB⟩
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, hT, neg_zero]
  · exact zdata_orth F C hlam e4 h0.symm

/-! ## sec. 2 and 3: the views along `J` and the splits -/

set_option maxHeartbeats 1000000 in
theorem final (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {lam : ℝ} (hlam : 0 < lam)
    (e4 : x 4 - x 5 = lam • (x 6 - x 2)) {h : ℝ} (hh : 0 < h)
    (hZy : ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0)
    (hZJ : ⟪x 6 - x 2, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0)
    (hZN : 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫)
    (hZ8 : 0 ≤ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫) (hMN : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0)
    (hDN : 0 < ⟪x 4 - x 6, x 5 - x 0⟫) (hyN0 : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) : False := by
  have hF := C.hF
  have hCR := h38_dom hF
  have hL : ¬ Gen.LexAny F := h38_hnl hF
  have hNS : ¬ Gen.SplitAny F := A48b.noSplit_of_dom F hCR
  have hO1 : OB1 x := hCR.1
  have hs := h38_hs hF
  have ht1 := C.ht1
  have inj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨h5N, h5u⟩ := n5facts F C e4
  have e3 := e3_of F C e4
  obtain ⟨S, hSd⟩ : ∃ S, s + t - 1 = S := ⟨_, rfl⟩
  rw [hSd] at e3
  have hS : 0 < S := by rw [← hSd]; linarith
  -- facet signs along `J` and the tilts
  have n0J : ⟪F.N 0, x 6 - x 2⟫ < 0 := fn F 0 6 2 (by decide) (by decide)
  have n1J : 0 < ⟪F.N 1, x 6 - x 2⟫ := fp F 1 6 2 (by decide) (by decide)
  have n2J : ⟪F.N 2, x 6 - x 2⟫ < 0 := fn F 2 6 2 (by decide) (by decide)
  have n3J : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
    have := fz F 3 4 5 (by decide) (by decide)
    rw [e4, real_inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  have n4J : 0 < ⟪F.N 4, x 6 - x 2⟫ := fp F 4 6 2 (by decide) (by decide)
  have n5J : ⟪F.N 5, x 6 - x 2⟫ = 0 := fz F 5 6 2 (by decide) (by decide)
  have n6J : ⟪F.N 6, x 6 - x 2⟫ < 0 := fn F 6 6 2 (by decide) (by decide)
  have n7J : ⟪F.N 7, x 6 - x 2⟫ = 0 := fz F 7 6 2 (by decide) (by decide)
  have n8J : 0 < ⟪F.N 8, x 6 - x 2⟫ := fp F 8 6 2 (by decide) (by decide)
  have n3y : ⟪F.N 3, x 2 - x 5⟫ < 0 := fn F 3 2 5 (by decide) (by decide)
  have n5y : 0 < ⟪F.N 5, x 2 - x 5⟫ := fp F 5 2 5 (by decide) (by decide)
  have n7y : 0 < ⟪F.N 7, x 2 - x 5⟫ := fp F 7 2 5 (by decide) (by decide)
  have n3m : 0 < ⟪F.N 3, x 5 - x 2⟫ := fp F 3 5 2 (by decide) (by decide)
  have n5m : ⟪F.N 5, x 5 - x 2⟫ < 0 := fn F 5 5 2 (by decide) (by decide)
  have n7m : ⟪F.N 7, x 5 - x 2⟫ < 0 := fn F 7 5 2 (by decide) (by decide)
  -- relative coordinates
  have R0 : ∀ w : ℝ³, ⟪x 0 - x 5, w⟫ = -⟪x 5 - x 0, w⟫ := fun w => by
    rw [← inner_neg_left, neg_sub]
  have R4 : ∀ w : ℝ³, ⟪x 4 - x 5, w⟫ = lam * ⟪x 6 - x 2, w⟫ := fun w => by
    rw [e4, real_inner_smul_left]
  have R3 : ∀ w : ℝ³, ⟪x 3 - x 5, w⟫ = S * ⟪x 5 - x 0, w⟫ + s * lam * ⟪x 6 - x 2, w⟫ := fun w => by
    rw [e3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have R3' : ∀ w : ℝ³, ⟪w, x 3 - x 5⟫ = S * ⟪w, x 5 - x 0⟫ + s * lam * ⟪w, x 6 - x 2⟫ := fun w => by
    rw [e3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have R6 : ∀ w : ℝ³, ⟪x 6 - x 5, w⟫ = ⟪x 2 - x 5, w⟫ + ⟪x 6 - x 2, w⟫ := fun w => by
    rw [← inner_add_left]; congr 1; abel
  have nN : ∀ v : ℝ³, ⟪v, x 0 - x 5⟫ = -⟪v, x 5 - x 0⟫ := fun v => by
    rw [← inner_neg_right, neg_sub]
  have nY : ∀ v : ℝ³, ⟪v, x 5 - x 2⟫ = -⟪v, x 2 - x 5⟫ := fun v => by
    rw [← inner_neg_right, neg_sub]
  have RS : ∀ a b : Fin 7, ∀ w : ℝ³, ⟪x a - x b, w⟫ = ⟪x a - x 5, w⟫ - ⟪x b - x 5, w⟫ :=
    fun a b w => by rw [← inner_sub_left]; congr 1; abel
  -- Gram atoms
  have hL0 : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (inj.ne (by decide)))
  have hcsy := cs_strict (x 2 - x 5) (x 6 - x 2) (F.N 3) hL0 n3J n3y.ne
  obtain ⟨L, gL⟩ : ∃ v, ⟪x 6 - x 2, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  obtain ⟨NJ, gNJ⟩ : ∃ v, ⟪x 5 - x 0, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  have gJN : ⟪x 6 - x 2, x 5 - x 0⟫ = NJ := by rw [real_inner_comm]; exact gNJ
  obtain ⟨yJ, gyJ⟩ : ∃ v, ⟪x 2 - x 5, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  have gJy : ⟪x 6 - x 2, x 2 - x 5⟫ = yJ := by rw [real_inner_comm]; exact gyJ
  obtain ⟨yN, gyN⟩ : ∃ v, ⟪x 2 - x 5, x 5 - x 0⟫ = v := ⟨_, rfl⟩
  have gNy : ⟪x 5 - x 0, x 2 - x 5⟫ = yN := by rw [real_inner_comm]; exact gyN
  obtain ⟨yy, gyy⟩ : ∃ v, ⟪x 2 - x 5, x 2 - x 5⟫ = v := ⟨_, rfl⟩
  obtain ⟨nn, gnn⟩ : ∃ v, ⟪x 5 - x 0, x 5 - x 0⟫ = v := ⟨_, rfl⟩
  obtain ⟨a1J, g1J⟩ : ∃ v, ⟪x 1 - x 5, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  obtain ⟨a1y, g1y⟩ : ∃ v, ⟪x 1 - x 5, x 2 - x 5⟫ = v := ⟨_, rfl⟩
  obtain ⟨n8N, g8N⟩ : ∃ v, ⟪F.N 8, x 5 - x 0⟫ = v := ⟨_, rfl⟩
  obtain ⟨n8J', g8J⟩ : ∃ v, ⟪F.N 8, x 6 - x 2⟫ = v := ⟨_, rfl⟩
  rw [gL] at hL0; rw [gyJ, gyy, gL] at hcsy; rw [g8J] at n8J
  -- the data in atoms
  have zJ : S * NJ + s * lam * L + h * NJ = 0 := by
    have := hZJ
    simp only [inner_add_right, real_inner_smul_right, R3', gJN, gL] at this
    linarith only [this]
  have zy : S * yN + s * lam * yJ + h * yN = 0 := by
    have := hZy
    simp only [inner_add_right, real_inner_smul_right, R3', gyN, gyJ] at this
    linarith only [this]
  have zN : 0 < S * nn + s * lam * NJ + h * nn := by
    have := hZN
    simp only [inner_add_right, real_inner_smul_right, R3', gnn, gNJ] at this
    linarith only [this]
  have e8 : S * n8N + s * lam * n8J' = lam * n8J' := by
    have h1 : ⟪F.N 8, x 3 - x 5⟫ = ⟪F.N 8, x 4 - x 5⟫ := by
      rw [F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
    rw [R3', e4, real_inner_smul_right, g8N, g8J] at h1
    exact h1
  have z8 : 0 ≤ lam * n8J' + h * n8N := by
    have := hZ8
    simp only [inner_add_right, real_inner_smul_right, R3', g8N, g8J] at this
    linarith only [this, e8]
  have mN : lam * NJ + nn ≤ 0 := by
    rw [RS 4 0] at hMN
    simp only [R4, R0, gJN, gnn] at hMN
    linarith only [hMN]
  have dN : 0 < lam * NJ - (yN + NJ) := by
    rw [RS 4 6] at hDN
    simp only [R4, R6, gJN, gyN] at hDN
    linarith only [hDN]
  rw [gyN] at hyN0
  obtain ⟨hm, hmL, hyJ, hkL, h64, hyNL⟩ := core (m := -NJ) (yJ := yJ) (yN := yN) (nn := nn) hL0 hS hs hlam hh
    (by linear_combination -zJ) (by linear_combination zy) (by linarith only [zN, mN, dN]) (by linarith only [zN, mN, dN]) (by linarith only [zN, mN, dN])
    hyN0 z8 e8 n8J
  have hk : S * NJ + s * lam * L = h * (-NJ) := by linear_combination zJ
  -- OB1 comparisons along `J`
  have hB0 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (inj.ne (by decide)))
  have hC0 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (inj.ne (by decide)))
  have hBC := hO1.2.2
  have ob1a : 0 < ⟪x 1 - x 2, x 6 - x 2⟫ := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel,
      inner_neg_left, inner_sub_right]
    linarith
  have ob1b : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 1) (x 6 - x 1)]
    linarith
  -- depths (relative to 5)
  have sJ : ∀ a b : Fin 7, ⟪x a - x b, x 6 - x 2⟫ = ⟪x a - x 5, x 6 - x 2⟫ - ⟪x b - x 5, x 6 - x 2⟫ :=
    fun a b => RS a b _
  have dJ40 : ⟪x 4 - x 0, x 6 - x 2⟫ = lam * L + NJ := by
    rw [sJ]; simp only [R4, R0, gL, gNJ]; ring
  have dJ32 : ⟪x 3 - x 2, x 6 - x 2⟫ = S * NJ + s * lam * L - yJ := by
    rw [sJ]; simp only [R3, gL, gNJ, gyJ]
  have dJ23 : ⟪x 2 - x 3, x 6 - x 2⟫ = yJ - (S * NJ + s * lam * L) := by
    rw [sJ]; simp only [R3, gL, gNJ, gyJ]
  have dJ43 : ⟪x 4 - x 3, x 6 - x 2⟫ = lam * L - (S * NJ + s * lam * L) := by
    rw [sJ]; simp only [R3, R4, gL, gNJ]
  have dJ03 : ⟪x 0 - x 3, x 6 - x 2⟫ = -NJ - (S * NJ + s * lam * L) := by
    rw [sJ]; simp only [R3, R0, gL, gNJ]
  have dJ13 : ⟪x 1 - x 3, x 6 - x 2⟫ = a1J - (S * NJ + s * lam * L) := by
    rw [sJ]; simp only [R3, gL, gNJ, g1J]
  have dJ01 : ⟪x 0 - x 1, x 6 - x 2⟫ = -NJ - a1J := by
    rw [sJ]; simp only [R0, gNJ, g1J]
  have dJ10 : ⟪x 1 - x 0, x 6 - x 2⟫ = a1J + NJ := by
    rw [sJ]; simp only [R0, gNJ, g1J]; ring
  have dJ05 : ⟪x 0 - x 5, x 6 - x 2⟫ = -NJ := by rw [R0, gNJ]
  have dJ35 : ⟪x 3 - x 5, x 6 - x 2⟫ = S * NJ + s * lam * L := by rw [R3, gNJ, gL]
  have dJ63 : ⟪x 6 - x 3, x 6 - x 2⟫ = yJ + L - (S * NJ + s * lam * L) := by
    rw [sJ]; simp only [R3, R6, gL, gNJ, gyJ]
  have dJ53 : ⟪x 5 - x 3, x 6 - x 2⟫ = -(S * NJ + s * lam * L) := by
    rw [← neg_sub, inner_neg_left, R3, gNJ, gL]
  have dy43 : ⟪x 4 - x 3, x 2 - x 5⟫ = lam * yJ - (S * yN + s * lam * yJ) := by
    rw [RS 4 3]; simp only [R3, R4, gJy, gNy]
  have dy03 : ⟪x 0 - x 3, x 2 - x 5⟫ = -yN - (S * yN + s * lam * yJ) := by
    rw [RS 0 3]; simp only [R3, R0, gJy, gNy]
  have dy13 : ⟪x 1 - x 3, x 2 - x 5⟫ = a1y - (S * yN + s * lam * yJ) := by
    rw [RS 1 3]; simp only [R3, gJy, gNy, g1y]
  have dn43 : ⟪x 4 - x 3, x 0 - x 5⟫ = S * nn + s * lam * NJ - lam * NJ := by
    rw [RS 4 3]; simp only [R3, R4, nN, gJN, gnn]; ring
  have dn03 : ⟪x 0 - x 3, x 0 - x 5⟫ = nn + (S * nn + s * lam * NJ) := by
    rw [RS 0 3]; simp only [R3, R0, nN, gJN, gnn]; ring
  -- the frame coordinates of `x3` (`q = 1`)
  have hp0 : 0 < Yf x 3 0 := (yf_pos' F 3 (Or.inl rfl)).1
  have hr1 : 1 < Yf x 3 2 := h38_hr hF
  have hx := hxY F 3
  rw [C.hq1, one_smul] at hx
  have keyL : ∀ w : ℝ³, ⟪w, x 3 - x 1⟫ = Yf x 3 0 * ⟪w, x 0 - x 1⟫ + ⟪w, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪w, x 6 - x 1⟫ := fun w => by
    rw [hx, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have keyR : ∀ w : ℝ³, ⟪x 3 - x 5, w⟫ - ⟪x 1 - x 5, w⟫ =
      Yf x 3 0 * (⟪x 0 - x 5, w⟫ - ⟪x 1 - x 5, w⟫) + (⟪x 2 - x 5, w⟫ - ⟪x 1 - x 5, w⟫) +
        Yf x 3 2 * (⟪x 6 - x 5, w⟫ - ⟪x 1 - x 5, w⟫) := fun w => by
    have := congrArg (fun v => ⟪v, w⟫) hx
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at this ⊢
    linear_combination this
  -- `p > 1` and `n3(B) = n3(C) < 0`
  have f50 := F.neg 5 0 (by decide)
  have f31 := F.neg 3 1 (by decide)
  have hp1 : 1 < Yf x 3 0 := by
    have k5 := keyL (F.N 5)
    simp only [S0xFac.inner_sub] at k5 h5N h5u
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at k5
    by_contra hc; push Not at hc
    linarith only [k5, h5N, h5u, mul_nonneg (sub_nonneg.2 hc) (neg_pos.2 f50).le]
  have n3B : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
    have k3 := keyL (F.N 3)
    have n3J' := n3J
    simp only [S0xFac.inner_sub] at k3 n3J' ⊢
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at k3
    have e : (1 + Yf x 3 2) * (F.f 3 (x 2) - F.f 3 (x 1)) = (Yf x 3 0 - 1) * F.f 3 (x 1) := by
      linear_combination -k3 - Yf x 3 2 * n3J'
    by_contra hc; push Not at hc
    linarith only [e, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Yf x 3 2) hc,
      mul_pos (by linarith : (0 : ℝ) < Yf x 3 0 - 1) (neg_pos.2 f31)]
  have n3C : ⟪F.N 3, x 6 - x 1⟫ < 0 := by
    rw [show x 6 - x 1 = (x 2 - x 1) + (x 6 - x 2) by abel, inner_add_right, n3J]; linarith only [n3B]
  have hT12 : ⟪F.N 5, x 2 - x 1⟫ = 0 := fz F 5 2 1 (by decide) (by decide)
  have hT16 : ⟪F.N 5, x 6 - x 1⟫ = 0 := fz F 5 6 1 (by decide) (by decide)
  have zJ5 : ⟪x 6 - x 2, F.N 5⟫ = 0 := by rw [real_inner_comm]; exact n5J
  have zJ3 : ⟪x 6 - x 2, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact n3J
  have hLL : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := by rw [gL]; exact hL0
  -- the heights `n5` of the rim edges
  have e5_32 : ⟪F.N 5, x 3 - x 2⟫ < 0 := fn F 5 3 2 (by decide) (by decide)
  have e5_43 : 0 < ⟪F.N 5, x 4 - x 3⟫ := by
    rw [show x 4 - x 3 = (x 4 - x 5) - (x 3 - x 5) by abel, inner_sub_right, e4,
      real_inner_smul_right, n5J]
    linarith only [h5u]
  have e5_04 : 0 < ⟪F.N 5, x 0 - x 4⟫ := by
    rw [show x 0 - x 4 = -(x 5 - x 0) - (x 4 - x 5) by abel, inner_sub_right, inner_neg_right, e4,
      real_inner_smul_right, n5J]
    linarith only [h5N]
  have e5_10 : 0 < ⟪F.N 5, x 1 - x 0⟫ := fp F 5 1 0 (by decide) (by decide)
  have e5_36 : ⟪F.N 5, x 3 - x 6⟫ < 0 := fn F 5 3 6 (by decide) (by decide)
  have e5_53 : 0 < ⟪F.N 5, x 5 - x 3⟫ := by rw [← neg_sub, inner_neg_right]; linarith only [h5u]
  have e5_05 : 0 < ⟪F.N 5, x 0 - x 5⟫ := by rw [← neg_sub, inner_neg_right]; linarith only [h5N]
  -- the case split on `z0 - z1`
  rcases lt_trichotomy (-NJ - a1J) 0 with hc | hc | hc
  · -- `z1 > z0`: view `V- = (J, -y, N)`, rim `0 1 6 3 5`
    apply hL
    refine gen_closer F cM (by norm_num) cM_inj _ _ cM_cyc (x 6 - x 2) (x 5 - x 2) (x 5 - x 0) ?_ ?_
      [(4, 0), (0, 1), (1, 2), (4, 3), (3, 2)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl n1J
      · exact Or.inr ⟨n3J, Or.inl n3m⟩
      · exact Or.inl n4J
      · exact Or.inl (by rw [g8J]; exact n8J)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by linarith only [n0J])
      · exact Or.inl (by linarith only [n2J])
      · exact Or.inr ⟨by rw [n5J, neg_zero], Or.inl (by linarith only [n5m])⟩
      · exact Or.inl (by linarith only [n6J])
      · exact Or.inr ⟨by rw [n7J, neg_zero], Or.inl (by linarith only [n7m])⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact llG (v := 5) (w := 0) (Or.inl (by rw [dJ05]; linarith only [hm]))
      · exact llG (v := 0) (w := 1) (Or.inl (by rw [dJ10]; linarith only [hc]))
      · exact llG (v := 1) (w := 6) (Or.inl ob1b)
      · exact llG (v := 5) (w := 3) (Or.inl (by rw [dJ35, hk]; exact mul_pos hh hm))
      · exact llG (v := 3) (w := 6) (Or.inl (by rw [dJ63, hk]; linarith only [hkL, h64]))
  · -- the tie `z1 = z0`: splits at corner 3
    apply hNS
    rcases le_or_gt h 1 with hle | hgt
    · -- base 12, view `V+ = (J, y, -N)`
      have lx03 : LexPos3 (1 * ⟪x 0 - x 3, x 6 - x 2⟫) (1 * ⟪x 0 - x 3, x 2 - x 5⟫)
          (1 * ⟪x 0 - x 3, x 0 - x 5⟫) := by
        rcases hle.lt_or_eq with hlt | heq
        · exact dr_pos (by rw [dJ03, hk]; linarith only [mul_pos (sub_pos.2 hlt) hm, hlt, hm])
        · subst heq
          exact dr_t2 (by rw [dJ03, hk]; ring) (by rw [dy03]; linarith only [zy, zN]) (by rw [dn03]; linarith only [zy, zN])
      have lx13 : LexPos3 (1 * ⟪x 1 - x 3, x 6 - x 2⟫) (1 * ⟪x 1 - x 3, x 2 - x 5⟫)
          (1 * ⟪x 1 - x 3, x 0 - x 5⟫) := by
        rcases hle.lt_or_eq with hlt | heq
        · exact dr_pos (by rw [dJ13, hk]; linarith only [mul_pos (sub_pos.2 hlt) hm, hc, hlt, hm])
        · subst heq
          have KJ := keyR (x 6 - x 2)
          have Ky := keyR (x 2 - x 5)
          simp only [R0, R3, R6, gL, gNJ, gyJ, g1J, gJy, gNy, gyy, g1y] at KJ Ky
          have t01 : -NJ - a1J = 0 := hc
          have ha := tieM (L := L) (m := -NJ) (yJ := yJ) (yN := yN) (yy := yy) (p := Yf x 3 0)
            (r := Yf x 3 2) (a := S * yN + s * lam * yJ - a1y) hL0 hp0 (by linarith only [hr1]) hcsy hyNL
            (by linear_combination KJ - zJ + (Yf x 3 0 + Yf x 3 2) * t01)
            (by linear_combination -Ky + (Yf x 3 0 + Yf x 3 2 + 1) * zy)
          exact dr_t1 (by rw [dJ13]; linarith only [hc, zJ, ha]) (by rw [dy13]; linarith only [hc, zJ, ha])
      refine Gen.splitAny_of_lex3 F (by norm_num) c12 c12_inj patP c12_ok (x 6 - x 2) (x 2 - x 5)
        (x 0 - x 5) (facP F n0J n1J n2J n3J n3y n4J n5J n5y n6J n7J n7y (by rw [g8J]; exact n8J))
        0 2 (by decide) (by decide) ((-1) * Minimality.det3 (x 6 - x 2) (F.N 5) (F.N 3)) ?_
      intro i hi j hj hjc
      rcases rows_c i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact rowH F zJ5 zJ3 hLL (dep := x 2 - x 3) (E := x 3 - x 2) (T := x 2 - x 1)
          (dr_neg (by rw [dJ23, hk]; linarith only [mul_pos hh hm, hyJ, hh, hm])) hT12
          (by have := mul_pos_of_neg_of_neg e5_32 n3B; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 4 - x 3) (E := x 4 - x 3) (T := x 2 - x 1)
          (dr_pos (by rw [dJ43, hk]; linarith only [mul_le_mul_of_nonneg_right hle hm.le, hmL, hle, hm])) hT12
          (by have := mul_neg_of_pos_of_neg e5_43 n3B; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 4 - x 3) (E := x 0 - x 4) (T := x 2 - x 1)
          (dr_pos (by rw [dJ43, hk]; linarith only [mul_le_mul_of_nonneg_right hle hm.le, hmL, hle, hm])) hT12
          (by have := mul_neg_of_pos_of_neg e5_04 n3B; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 0 - x 3) (E := x 0 - x 4) (T := x 2 - x 1) lx03 hT12
          (by have := mul_neg_of_pos_of_neg e5_04 n3B; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 0 - x 3) (E := x 1 - x 0) (T := x 2 - x 1) lx03 hT12
          (by have := mul_neg_of_pos_of_neg e5_10 n3B; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 1 - x 3) (E := x 1 - x 0) (T := x 2 - x 1) lx13 hT12
          (by have := mul_neg_of_pos_of_neg e5_10 n3B; linarith only [this])
    · -- base 16, view `V- = (J, -y, N)`
      have hkm : -NJ < h * (-NJ) := by linarith only [mul_pos (sub_pos.2 hgt) hm, hgt, hm]
      refine Gen.splitAny_of_lex3 F (by norm_num) c16 c16_inj patM c16_ok (x 6 - x 2) (x 5 - x 2)
        (x 5 - x 0) (facM F n0J n1J n2J n3J n3m n4J n5J n5m n6J n7J n7m (by rw [g8J]; exact n8J))
        0 2 (by decide) (by decide) (1 * Minimality.det3 (x 6 - x 2) (F.N 5) (F.N 3)) ?_
      intro i hi j hj hjc
      rcases rows_c i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact rowH F zJ5 zJ3 hLL (dep := x 6 - x 3) (E := x 3 - x 6) (T := x 6 - x 1)
          (dr_pos (by rw [dJ63, hk]; linarith only [hkL, h64])) hT16
          (by have := mul_pos_of_neg_of_neg e5_36 n3C; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 5 - x 3) (E := x 5 - x 3) (T := x 6 - x 1)
          (dr_neg (by rw [dJ53, hk]; linarith only [mul_pos hh hm, hm, hkm])) hT16
          (by have := mul_neg_of_pos_of_neg e5_53 n3C; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 5 - x 3) (E := x 0 - x 5) (T := x 6 - x 1)
          (dr_neg (by rw [dJ53, hk]; linarith only [mul_pos hh hm, hm, hkm])) hT16
          (by have := mul_neg_of_pos_of_neg e5_05 n3C; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 0 - x 3) (E := x 0 - x 5) (T := x 6 - x 1)
          (dr_neg (by rw [dJ03, hk]; linarith only [hkm])) hT16
          (by have := mul_neg_of_pos_of_neg e5_05 n3C; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 0 - x 3) (E := x 1 - x 0) (T := x 6 - x 1)
          (dr_neg (by rw [dJ03, hk]; linarith only [hkm])) hT16
          (by have := mul_neg_of_pos_of_neg e5_10 n3C; linarith only [this])
      · exact rowH F zJ5 zJ3 hLL (dep := x 1 - x 3) (E := x 1 - x 0) (T := x 6 - x 1)
          (dr_neg (by rw [dJ13, hk]; linarith only [hc, hkm])) hT16
          (by have := mul_neg_of_pos_of_neg e5_10 n3C; linarith only [this])
  · -- `z1 < z0`: view `V+ = (J, y, -N)`, rim `0 1 2 3 4`
    apply hL
    have l34 : LL x (x 6 - x 2) (x 2 - x 5) (x 0 - x 5) 3 4 := by
      rcases hkL.lt_or_eq with hlt | heq
      · exact llG (Or.inl (by rw [dJ43, hk]; linarith only [hlt]))
      · obtain ⟨t1, t2⟩ := tieK (L := L) (m := -NJ) (yJ := yJ) (yN := yN) (nn := nn) hS hs hm hh (by linear_combination -zJ)
          (by linear_combination zy) (by linarith only [zN]) heq
        exact llG (Or.inr ⟨by rw [dJ43, hk]; linarith only [hkL, heq, t1], Or.inr ⟨by rw [dy43]; linarith only [hkL, heq, t1],
          by rw [dn43]; linarith only [t2]⟩⟩)
    refine gen_closer F cP (by norm_num) cP_inj _ _ cP_cyc (x 6 - x 2) (x 2 - x 5) (x 0 - x 5) ?_ ?_
      [(2, 1), (1, 0), (0, 4), (2, 3), (3, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl n1J
      · exact Or.inl n4J
      · exact Or.inr ⟨n5J, Or.inl n5y⟩
      · exact Or.inr ⟨n7J, Or.inl n7y⟩
      · exact Or.inl (by rw [g8J]; exact n8J)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl (by linarith only [n0J])
      · exact Or.inl (by linarith only [n2J])
      · exact Or.inr ⟨by rw [n3J, neg_zero], Or.inl (by linarith only [n3y])⟩
      · exact Or.inl (by linarith only [n6J])
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact llG (v := 2) (w := 1) (Or.inl ob1a)
      · exact llG (v := 1) (w := 0) (Or.inl (by rw [dJ01]; linarith only [hc]))
      · exact llG (v := 0) (w := 4) (Or.inl (by rw [dJ40]; linarith only [hmL]))
      · exact llG (v := 2) (w := 3) (Or.inl (by rw [dJ32, hk]; linarith only [mul_pos hh hm, hyJ, hh, hm]))
      · exact l34

/-- **A52**: the parallel-edge stratum is empty on `PgCtx`. -/
theorem parRes : A48.ParRes := by
  intro x F s t C hP
  obtain ⟨lam, hlam, e4⟩ := hP
  obtain ⟨h, hh, hZy, hZJ, hZN, hZ8, hMN, hDN, hyN⟩ := zdata F C hlam e4
  exact final F C hlam e4 hh hZy hZJ hZN hZ8 hMN hDN hyN

end Minimality.A52
