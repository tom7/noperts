module

public import Minimality.A42ge
public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.PgAsm
public import Minimality.PgTie
public import Minimality.G11bN3Close
public import Minimality.SwOpen
public import Minimality.FEndPg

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
open Minimality.A42ge

namespace Minimality.A48

variable {x : Fin 7 → ℝ³}

/-! ## the rim `0 4 6 2 5`, base edge `62`, pattern (3, 6, 7, 8 up) -/

def cycA48 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem cycA48_inj : Function.Injective cycA48 := by decide

def patA48 : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8)

theorem cycA48_ok : S0xCycOK s0x_S24 cycA48 patA48 := by
  unfold S0xCycOK; decide

theorem rows_casesF : ∀ i j : Fin 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide

theorem rows_cases : ∀ i j : ZMod 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rows_casesF

theorem rows_cases4F : ∀ i j : Fin 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) := by decide

theorem rows_cases4 : ∀ i j : ZMod 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) := rows_cases4F

/-! ## the pure rows -/

/-- the data of one split row at the view `(Z, d1, d2)`. -/
def RowOK48 (Z d1 d2 : ℝ³) (σ : ℝ) (dep E T : ℝ³) : Prop :=
  ∃ s : ℝ, LexPos3 (s * ⟪dep, Z⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫) ∧
    LexPos3 (σ * s * Minimality.det3 E T Z) (σ * s * Minimality.det3 E T d1)
      (σ * s * Minimality.det3 E T d2)

theorem gram_row (E T Z Np N3 : ℝ³) (h1 : ⟪Z, Np⟫ = 0) (h2 : ⟪Z, N3⟫ = 0) :
    Minimality.det3 E T Z * Minimality.det3 Z Np N3 =
      ⟪Z, Z⟫ * (⟪E, Np⟫ * ⟪T, N3⟫ - ⟪E, N3⟫ * ⟪T, Np⟫) := by
  have := Gen.det3_mul_det3_ortho E T Z Z Np N3
  rw [this, h1, h2]; ring

theorem rowOK_first {Z d1 d2 Np N3 dep E T : ℝ³} (zNp : ⟪Z, Np⟫ = 0) (z3 : ⟪Z, N3⟫ = 0)
    (zz : 0 < ⟪Z, Z⟫) (s0 s : ℝ)
    (h1 : LexPos3 (s * ⟪dep, Z⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫))
    (hc : 0 < s0 * s * (⟪E, Np⟫ * ⟪T, N3⟫ - ⟪E, N3⟫ * ⟪T, Np⟫)) :
    RowOK48 Z d1 d2 (s0 * Minimality.det3 Z Np N3) dep E T := by
  refine ⟨s, h1, Or.inl ?_⟩
  have h := gram_row E T Z Np N3 zNp z3
  have : (s0 * Minimality.det3 Z Np N3) * s * Minimality.det3 E T Z =
      ⟪Z, Z⟫ * (s0 * s * (⟪E, Np⟫ * ⟪T, N3⟫ - ⟪E, N3⟫ * ⟪T, Np⟫)) := by
    linear_combination (s0 * s) * h
  rw [this]; exact mul_pos zz hc

/-- the metric data of the frame `(Z, Np, N3)` on the rim vectors `y = x2-x5`, `A = x4-x5`,
`G = x6-x5`, `N = x5-x0`. -/
structure FD48 (y A G N Z Np N3 : ℝ³) (a b d A1 G1 q nz : ℝ) : Prop where
  zNp : ⟪Z, Np⟫ = 0
  z3 : ⟪Z, N3⟫ = 0
  zz : 0 < ⟪Z, Z⟫
  yZ : ⟪y, Z⟫ = 0
  AZ : ⟪A, Z⟫ = 0
  GZ : ⟪G, Z⟫ = 0
  NZ : ⟪N, Z⟫ = nz
  hnz : 0 < nz
  yP : ⟪y, Np⟫ = a
  AP : ⟪A, Np⟫ = A1
  GP : ⟪G, Np⟫ = G1
  NP : ⟪N, Np⟫ = q
  y3 : ⟪y, N3⟫ = -b
  A3 : ⟪A, N3⟫ = 0
  G3 : ⟪G, N3⟫ = -d
  N3' : ⟪N, N3⟫ = 0
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  hq : 0 < q
  hA1 : A1 < 0
  hAq : A1 + q < 0
  hG : G1 < A1

section rows
variable {y A G N Z Np N3 : ℝ³} {a b d A1 G1 q nz : ℝ}

/-- case P (`d > b`, corner 4): rows. -/
theorem rowP_00 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < d - b)
    {dep E T : ℝ³} (hdep : dep = -(A + N)) (hE : E = A + N) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 (-1) (Or.inl ?_) ?_
  · simp only [inner_neg_left, inner_add_left, AZ, NZ]; linarith
  · simp only [inner_neg_left, inner_add_left, inner_sub_left, AP, NP, A3, N3', y3, G3, yP, GP]
    nlinarith [mul_pos (neg_pos.2 hAq) hP]

theorem rowP_12 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz)
    {dep E T : ℝ³} (hdep : dep = G - A) (hE : E = G - A) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 1 (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [inner_sub_left, AZ, GZ]; ring
  · simp only [inner_sub_left, real_inner_smul_right, AP, GP]; nlinarith
  · simp only [inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos hd ha, mul_pos hb (sub_pos.2 hG), mul_pos hd (neg_pos.2 hA1)]

theorem rowP_33 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < d - b)
    {dep E T : ℝ³} (hdep : dep = y - A) (hE : E = -y) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [inner_sub_left, yZ, AZ]; ring
  · simp only [inner_sub_left, real_inner_smul_right, AP, yP]; nlinarith
  · simp only [inner_neg_left, inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos ha hd, mul_pos hb (sub_pos.2 hG), mul_pos ha hP]

theorem rowP_34 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < d - b)
    {dep E T : ℝ³} (hdep : dep = -A) (hE : E = -y) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [inner_neg_left, AZ]; ring
  · simp only [inner_neg_left, real_inner_smul_right, AP]; nlinarith
  · simp only [inner_neg_left, inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos ha hd, mul_pos hb (sub_pos.2 hG), mul_pos ha hP]

theorem rowP_44 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < d - b)
    {dep E T : ℝ³} (hdep : dep = -A) (hE : E = -N) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [inner_neg_left, AZ]; ring
  · simp only [inner_neg_left, real_inner_smul_right, AP]; nlinarith
  · simp only [inner_neg_left, inner_sub_left, NP, N3', y3, G3, yP, GP]
    nlinarith [mul_pos hq hP]

theorem rowP_40 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < d - b)
    {dep E T : ℝ³} (hdep : dep = -(A + N)) (hE : E = -N) (hT : T = y - G) :
    RowOK48 Z ((-1 : ℝ) • Np) N3 (1 * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz 1 (-1) (Or.inl ?_) ?_
  · simp only [inner_neg_left, inner_add_left, AZ, NZ]; linarith
  · simp only [inner_neg_left, inner_sub_left, NP, N3', y3, G3, yP, GP]
    nlinarith [mul_pos hq hP]

/-- case N (`d < b`, corner 5): rows. -/
theorem rowN_00 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < b - d)
    {dep E T : ℝ³} (hdep : dep = -N) (hE : E = A + N) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) (-1) (Or.inl ?_) ?_
  · simp only [inner_neg_left, NZ]; linarith
  · simp only [inner_neg_left, inner_add_left, inner_sub_left, AP, NP, A3, N3', y3, G3, yP, GP]
    nlinarith [mul_pos (neg_pos.2 hAq) hP]

theorem rowN_01 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < b - d)
    {dep E T : ℝ³} (hdep : dep = A) (hE : E = A + N) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [AZ]; ring
  · simp only [real_inner_smul_right, AP]; nlinarith
  · simp only [inner_add_left, inner_sub_left, AP, NP, A3, N3', y3, G3, yP, GP]
    nlinarith [mul_pos (neg_pos.2 hAq) hP]

theorem rowN_11 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz)
    {dep E T : ℝ³} (hdep : dep = A) (hE : E = G - A) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [AZ]; ring
  · simp only [real_inner_smul_right, AP]; nlinarith
  · simp only [inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos hd ha, mul_pos hb (sub_pos.2 hG), mul_pos hd (neg_pos.2 hA1)]

theorem rowN_12 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz)
    {dep E T : ℝ³} (hdep : dep = G) (hE : E = G - A) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) (-1) (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [GZ]; ring
  · simp only [real_inner_smul_right, GP]; nlinarith
  · simp only [inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos hd ha, mul_pos hb (sub_pos.2 hG), mul_pos hd (neg_pos.2 hA1)]

theorem rowN_33 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz)
    {dep E T : ℝ³} (hdep : dep = y) (hE : E = -y) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) 1 (Or.inr ⟨?_, Or.inl ?_⟩) ?_
  · simp only [yZ]; ring
  · simp only [real_inner_smul_right, yP]; nlinarith
  · simp only [inner_neg_left, inner_sub_left, AP, GP, A3, G3, y3, yP]
    nlinarith [mul_pos ha hd, mul_pos hb (neg_pos.2 (show G1 < 0 by linarith))]

theorem rowN_40 (h : FD48 y A G N Z Np N3 a b d A1 G1 q nz) (hP : 0 < b - d)
    {dep E T : ℝ³} (hdep : dep = -N) (hE : E = -N) (hT : T = y - G) :
    RowOK48 Z ((1 : ℝ) • Np) N3 ((-1) * Minimality.det3 Z Np N3) dep E T := by
  obtain ⟨zNp, z3, zz, yZ, AZ, GZ, NZ, hnz, yP, AP, GP, NP, y3, A3, G3, N3', ha, hb, hd, hq, hA1, hAq, hG⟩ := h
  subst hdep hE hT
  refine rowOK_first zNp z3 zz (-1) (-1) (Or.inl ?_) ?_
  · simp only [inner_neg_left, NZ]; linarith
  · simp only [inner_neg_left, inner_sub_left, NP, N3', y3, G3, yP, GP]
    nlinarith [mul_pos hq hP]

end rows

/-! ## the context -/

/-- the endpoint data of the coplanar case (`n8(Z) > 0`): the sweep signs at `Z`, `y.Z = T.Z = D.Z = 0`,
`N.Z > 0` and the three `section 1a` inequalities `y.N > 0`, `M.N < 0`, `D.N > 0`. -/
structure CoplData (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (Z : ℝ³) : Prop where
  hS : SweepSigns F Z
  h8 : 0 < ⟪F.N 8, Z⟫
  hNZ : 0 < ⟪x 5 - x 0, Z⟫
  hyZ : ⟪x 2 - x 5, Z⟫ = 0
  hTZ : ⟪x 2 - x 6, Z⟫ = 0
  hDZ : ⟪x 4 - x 6, Z⟫ = 0
  hyN : 0 < ⟪x 2 - x 5, x 5 - x 0⟫
  hMN : ⟪x 4 - x 0, x 5 - x 0⟫ < 0
  hDN : 0 < ⟪x 4 - x 6, x 5 - x 0⟫

theorem fd_of_copl (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (C : CoplData x F Z) :
    ∃ (Np : ℝ³) (a b d A1 G1 q nz : ℝ),
      FD48 (x 2 - x 5) (x 4 - x 5) (x 6 - x 5) (x 5 - x 0) Z Np (F.N 3) a b d A1 G1 q nz ∧
      ⟪F.N 3, x 2 - x 6⟫ = d - b ∧ ⟪F.N 3, Np⟫ = 0 ∧ ⟪Np, Np⟫ = q ∧ a = ⟪x 2 - x 5, x 5 - x 0⟫ := by
  obtain ⟨hS, h8, hNZ, hyZ, hTZ, hDZ, hyN, hMN, hDN⟩ := C
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  have eA : x 4 - x 5 = (x 4 - x 6) - (x 2 - x 6) + (x 2 - x 5) := by abel
  have eG : x 6 - x 5 = (x 2 - x 5) - (x 2 - x 6) := by abel
  have eM : x 4 - x 0 = (x 4 - x 5) + (x 5 - x 0) := by abel
  have eD : x 4 - x 6 = (x 4 - x 5) - (x 6 - x 5) := by abel
  have eT : x 2 - x 6 = (x 2 - x 5) - (x 6 - x 5) := by abel
  have hAZ : ⟪x 4 - x 5, Z⟫ = 0 := by
    rw [eA]; simp only [inner_add_left, inner_sub_left, hDZ, hTZ, hyZ]; ring
  have hGZ : ⟪x 6 - x 5, Z⟫ = 0 := by
    rw [eG]; simp only [inner_sub_left, hTZ, hyZ]; ring
  have hzz : 0 < ⟪Z, Z⟫ := real_inner_self_pos.2 (by rintro rfl; simp at hNZ)
  have h3y : ⟪F.N 3, x 2 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; have := F.neg 3 2 (by decide); linarith
  have h3G : ⟪F.N 3, x 6 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; have := F.neg 3 6 (by decide); linarith
  have h3A : ⟪F.N 3, x 4 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 4 (by decide)]; ring
  have h3N : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have h3n : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.2 (by intro h; rw [h] at h3y; simp at h3y)
  obtain ⟨Np, hNp⟩ : ∃ Np : ℝ³, Np = (x 5 - x 0) - (⟪x 5 - x 0, Z⟫ / ⟪Z, Z⟫) • Z := ⟨_, rfl⟩
  have hNpP : ∀ P : ℝ³, ⟪P, Np⟫ = ⟪P, x 5 - x 0⟫ - (⟪x 5 - x 0, Z⟫ / ⟪Z, Z⟫) * ⟪P, Z⟫ := by
    intro P; rw [hNp, inner_sub_right, real_inner_smul_right]
  have zNp : ⟪Z, Np⟫ = 0 := by
    rw [hNpP, real_inner_comm Z (x 5 - x 0)]; field_simp; ring
  have z3 : ⟪Z, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact s3
  have yP : ⟪x 2 - x 5, Np⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [hNpP, hyZ]; ring
  have AP : ⟪x 4 - x 5, Np⟫ = ⟪x 4 - x 5, x 5 - x 0⟫ := by rw [hNpP, hAZ]; ring
  have GP : ⟪x 6 - x 5, Np⟫ = ⟪x 6 - x 5, x 5 - x 0⟫ := by rw [hNpP, hGZ]; ring
  have NPe : ⟪x 5 - x 0, Np⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - (⟪x 5 - x 0, Z⟫ / ⟪Z, Z⟫) * ⟪x 5 - x 0, Z⟫ :=
    hNpP _
  have hNpne : Np ≠ 0 := by
    intro h; rw [h] at yP; simp at yP; linarith
  have NPN : ⟪x 5 - x 0, Np⟫ = ⟪Np, Np⟫ := by
    have : ⟪Np, Np⟫ = ⟪x 5 - x 0, Np⟫ - (⟪x 5 - x 0, Z⟫ / ⟪Z, Z⟫) * ⟪Z, Np⟫ := by
      nth_rewrite 1 [hNp]; rw [inner_sub_left, real_inner_smul_left]
    rw [this, zNp]; ring
  have hq : 0 < ⟪x 5 - x 0, Np⟫ := by rw [NPN]; exact real_inner_self_pos.2 hNpne
  have hcnz : 0 ≤ (⟪x 5 - x 0, Z⟫ / ⟪Z, Z⟫) * ⟪x 5 - x 0, Z⟫ :=
    mul_nonneg (div_nonneg hNZ.le hzz.le) hNZ.le
  have hn2 : 0 ≤ ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_nonneg
  have hM : ⟪x 4 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫ < 0 := by
    rw [eM] at hMN; rw [inner_add_left] at hMN; exact hMN
  have hD : 0 < ⟪x 4 - x 5, x 5 - x 0⟫ - ⟪x 6 - x 5, x 5 - x 0⟫ := by
    rw [eD, inner_sub_left] at hDN; exact hDN
  refine ⟨Np, ⟪x 2 - x 5, x 5 - x 0⟫, -⟪F.N 3, x 2 - x 5⟫, -⟪F.N 3, x 6 - x 5⟫,
    ⟪x 4 - x 5, x 5 - x 0⟫, ⟪x 6 - x 5, x 5 - x 0⟫, ⟪x 5 - x 0, Np⟫, ⟪x 5 - x 0, Z⟫,
    ⟨zNp, z3, hzz, hyZ, hAZ, hGZ, rfl, hNZ, yP, AP, GP, rfl, ?_, ?_, ?_, ?_, hyN, ?_, ?_, hq, ?_, ?_, ?_⟩,
    ?_, ?_, NPN.symm, rfl⟩
  · rw [real_inner_comm]; ring
  · rw [real_inner_comm]; exact h3A
  · rw [real_inner_comm]; ring
  · rw [real_inner_comm]; exact h3N
  · linarith
  · linarith
  · linarith
  · rw [NPe]; linarith
  · linarith
  · rw [eT, inner_sub_right]; ring
  · rw [hNpP, h3N, s3]; ring

/-! ## the split -/

theorem facets48 (F : S0xFac 9 s0x_S24 x) {Z Np : ℝ³} (s2 : ℝ) (hS : SweepSigns F Z)
    (h8 : 0 < ⟪F.N 8, Z⟫) (h3Np : ⟪F.N 3, Np⟫ = 0) (h3n : 0 < ⟪F.N 3, F.N 3⟫) :
    ∀ t : Fin 9, LexPos3 (if patA48 t then ⟪F.N t, Z⟫ else -⟪F.N t, Z⟫)
      (if patA48 t then ⟪F.N t, s2 • Np⟫ else -⟪F.N t, s2 • Np⟫)
      (if patA48 t then ⟪F.N t, F.N 3⟫ else -⟪F.N t, F.N 3⟫) := by
  obtain ⟨s0, s1, s2', s4, s5, s3, s6, s7⟩ := hS
  intro t
  fin_cases t
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)
  · refine Or.inr ⟨by simpa [patA48] using s3, Or.inr ⟨?_, ?_⟩⟩
    · simp [patA48, real_inner_smul_right, h3Np]
    · simpa [patA48] using h3n
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)
  · exact Or.inl (by simp [patA48]; linarith)

theorem copl_splitP (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (C : CoplData x F Z)
    (hP : 0 < ⟪F.N 3, x 2 - x 6⟫) : Gen.SplitAny F := by
  obtain ⟨Np, a, b, d, A1, G1, q, nz, h, hT, h3Np, -, -⟩ := fd_of_copl F C
  have hP' : 0 < d - b := by rw [← hT]; exact hP
  have h3n : 0 < ⟪F.N 3, F.N 3⟫ := by
    have := h.hb; have y3 := h.y3
    exact real_inner_self_pos.2 (by intro h0; rw [h0] at y3; simp at y3; linarith)
  refine Gen.splitAny_of_lex3 F (by norm_num) cycA48 cycA48_inj patA48 cycA48_ok Z
    ((-1 : ℝ) • Np) (F.N 3) (facets48 F (-1) C.hS C.h8 h3Np h3n) 2 1 (by decide) (by decide)
    (1 * Minimality.det3 Z Np (F.N 3)) ?_
  intro i hi j hj hjc
  rcases rows_cases i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact rowP_00 h hP' (by show x 0 - x 4 = _; abel) (by show x 4 - x 0 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowP_12 h (by show x 6 - x 4 = _; abel) (by show x 6 - x 4 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowP_33 h hP' (by show x 2 - x 4 = _; abel) (by show x 5 - x 2 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowP_34 h hP' (by show x 5 - x 4 = _; abel) (by show x 5 - x 2 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowP_44 h hP' (by show x 5 - x 4 = _; abel) (by show x 0 - x 5 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowP_40 h hP' (by show x 0 - x 4 = _; abel) (by show x 0 - x 5 = _; abel)
      (by show x 2 - x 6 = _; abel)

theorem copl_splitN (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (C : CoplData x F Z)
    (hN : ⟪F.N 3, x 2 - x 6⟫ < 0) : Gen.SplitAny F := by
  obtain ⟨Np, a, b, d, A1, G1, q, nz, h, hT, h3Np, -, -⟩ := fd_of_copl F C
  have hP' : 0 < b - d := by rw [hT] at hN; linarith
  have h3n : 0 < ⟪F.N 3, F.N 3⟫ := by
    have := h.hb; have y3 := h.y3
    exact real_inner_self_pos.2 (by intro h0; rw [h0] at y3; simp at y3; linarith)
  refine Gen.splitAny_of_lex3 F (by norm_num) cycA48 cycA48_inj patA48 cycA48_ok Z
    ((1 : ℝ) • Np) (F.N 3) (facets48 F 1 C.hS C.h8 h3Np h3n) 2 4 (by decide) (by decide)
    ((-1) * Minimality.det3 Z Np (F.N 3)) ?_
  intro i hi j hj hjc
  rcases rows_cases4 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact rowN_00 h hP' (by show x 0 - x 5 = _; abel) (by show x 4 - x 0 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowN_01 h hP' (by show x 4 - x 5 = _; abel) (by show x 4 - x 0 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowN_11 h (by show x 4 - x 5 = _; abel) (by show x 6 - x 4 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowN_12 h (by show x 6 - x 5 = _; abel) (by show x 6 - x 4 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowN_33 h (by show x 2 - x 5 = _; abel) (by show x 5 - x 2 = _; abel)
      (by show x 2 - x 6 = _; abel)
  · exact rowN_40 h hP' (by show x 0 - x 5 = _; abel) (by show x 0 - x 5 = _; abel)
      (by show x 2 - x 6 = _; abel)

/-! ## section 1a: the three inequalities on the positive branch -/

theorem dn_pos48 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) : 0 < ⟪x 4 - x 6, x 5 - x 0⟫ := by
  have hF := C.hF
  have hO := C.hO
  have hCR := h38_dom hF
  have hpd : Yf x 5 0 ≤ Yf x 3 0 := by
    have h1 := C.hu5
    rw [n5_u F] at h1
    have h5 := F.neg 5 0 (by decide)
    by_contra hlt; push Not at hlt
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hlt) h5]
  have hQ : HighQ1 x F t := by
    rcases high38_reduce_h38 hF hO with h1 | h1 | h1
    · exact absurd h1.2.2.1 (not_lt.2 hpd)
    · exact absurd h1.2.2.1 (not_lt.2 hpd)
    · exact h1
  obtain ⟨-, -, -, hCN, -, -, -, hNP0, -, -⟩ := hQ
  have hw := w_pos hCR
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  have hcoef := A35.w7_x4 F
  have eD : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  have eB : x 2 - x 1 = ((x 2 - x 5) + (x 5 - x 0)) + (x 0 - x 1) := by abel
  rw [inner_add_right, real_inner_smul_right] at hNP0
  have c1 := real_inner_comm (x 5 - x 0) (x 0 - x 1)
  have c2 := real_inner_comm (x 5 - x 0) (x 6 - x 1)
  rw [← c1, ← c2] at hNP0
  have hAN : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by nlinarith [mul_nonneg hw.le (neg_nonneg.2 hCN)]
  have hBN : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
    rw [eB, inner_add_left, inner_add_left]
    have := (real_inner_self_nonneg : 0 ≤ ⟪x 5 - x 0, x 5 - x 0⟫)
    linarith
  have hCNe : ⟪x 6 - x 1, x 5 - x 0⟫ * omega3 x = -⟪x 0 - x 1, x 5 - x 0⟫ := by
    linear_combination hNP0
  rw [eD, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  have key : 0 < omega3 x * (Yf x 4 1 * ⟪x 2 - x 1, x 5 - x 0⟫ +
      Yf x 4 0 * ⟪x 0 - x 1, x 5 - x 0⟫ + (Yf x 4 2 - 1) * ⟪x 6 - x 1, x 5 - x 0⟫) := by
    have : omega3 x * (Yf x 4 1 * ⟪x 2 - x 1, x 5 - x 0⟫ +
      Yf x 4 0 * ⟪x 0 - x 1, x 5 - x 0⟫ + (Yf x 4 2 - 1) * ⟪x 6 - x 1, x 5 - x 0⟫) =
      (omega3 x * Yf x 4 0 - Yf x 4 2 + 1) * ⟪x 0 - x 1, x 5 - x 0⟫ +
        omega3 x * Yf x 4 1 * ⟪x 2 - x 1, x 5 - x 0⟫ := by
      linear_combination (Yf x 4 2 - 1) * hCNe
    rw [this]
    nlinarith [mul_nonneg hAN (show 0 ≤ omega3 x * Yf x 4 0 - Yf x 4 2 + 1 by linarith),
      mul_pos (mul_pos hw hb) hBN]
  have := pos_of_mul_pos_right key hw.le
  linarith

theorem mn_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) : ⟪x 4 - x 0, x 5 - x 0⟫ < 0 := by
  have hF := C.hF
  have hCR := h38_dom hF
  have hyu : ⟪x 2 - x 5, x 3 - x 5⟫ < 0 := PgAsm.pgYu x F s t C hpos
  have hx3 := h38_hx3 hF
  have hs := h38_hs hF
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have hyM : ⟪x 2 - x 5, x 4 - x 0⟫ < 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hyu
    have := C.ht1
    nlinarith [mul_nonneg (sub_nonneg.2 this) hpos.le]
  have hmW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := (hF.toCrownFacts).mW
  have hdec := A38b.N_decomp F hCR.1
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hAB : A025 x + B025 x = ⟪x 2 - x 0, x 2 - x 0⟫ := by
    rw [G11bN3Close.n3c_AB x, show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_neg]
  have eE : x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) := by abel
  have hEN : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := (hF.toCrownFacts).b2p
  have hEE : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
    have e1 : ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 2 - x 5, x 2 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have e2 : ⟪x 2 - x 5, x 2 - x 0⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ + ⟪x 2 - x 5, x 5 - x 0⟫ := by
      rw [eE, inner_add_right]
    have := (real_inner_self_nonneg : 0 ≤ ⟪x 2 - x 5, x 2 - x 5⟫)
    linarith
  have hD : 0 < A025 x + B025 x := by rw [hAB]; linarith
  set η := ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) with hη
  have hη0 : 0 < η := div_pos hEN hD
  have hη1 : η < 1 := by rw [hη, div_lt_one hD, hAB]; exact hEE
  have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ = Yf x 5 2 * ⟪x 4 - x 0, Wn x⟫ + η * ⟪x 4 - x 0, x 2 - x 0⟫ := by
    conv_lhs => rw [hdec]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hME : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 4 - x 0, x 2 - x 5⟫ + ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [← inner_add_right, ← eE]
  have hc := real_inner_comm (x 4 - x 0) (x 2 - x 5)
  rw [hME] at hMN
  by_contra hge; push Not at hge
  have hyM' : ⟪x 4 - x 0, x 2 - x 5⟫ < 0 := by linarith
  nlinarith [mul_nonneg hf.le (neg_nonneg.2 hmW), mul_pos hη0 (neg_pos.2 hyM'),
    mul_nonneg (sub_pos.2 hη1).le hge]

/-! ## the parallel-edge stratum -/

/-- the parallel-edge stratum (1): `x4 - x5 = lambda (x6 - x2)`, `lambda > 0`. -/
def ParEdge (x : Fin 7 → ℝ³) : Prop := ∃ lam : ℝ, 0 < lam ∧ x 4 - x 5 = lam • (x 6 - x 2)

/-- `n3(T) = 0` on the coplanar endpoint gives the parallel edge and the metric equality (15). -/
theorem copl_T0 (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (C : CoplData x F Z)
    (hT0 : ⟪F.N 3, x 2 - x 6⟫ = 0) :
    ParEdge x ∧
    ⟪x 2 - x 5, x 5 - x 0⟫ * ⟪x 2 - x 6, x 2 - x 6⟫ =
      ⟪x 2 - x 5, x 2 - x 6⟫ * ⟪x 5 - x 0, x 2 - x 6⟫ ∧ 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
  obtain ⟨Np, a, b, d, A1, G1, q, nz, h, hT, h3Np, hNN, haeq⟩ := fd_of_copl F C
  have hq0 : q ≠ 0 := h.hq.ne'
  have hdb : d = b := by linarith
  have hT1 : 0 < a - G1 := by linarith [h.ha, h.hG, h.hA1]
  have eT : x 2 - x 6 = (x 2 - x 5) - (x 6 - x 5) := by abel
  have hTZ : ⟪x 2 - x 6, Z⟫ = 0 := by rw [eT, inner_sub_left, h.yZ, h.GZ]; ring
  have hTP : ⟪x 2 - x 6, Np⟫ = a - G1 := by rw [eT, inner_sub_left, h.yP, h.GP]
  have hT3 : ⟪x 2 - x 6, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hT0
  have hN3 : ⟪Np, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact h3Np
  have hZN : ⟪Np, Z⟫ = 0 := by rw [real_inner_comm]; exact h.zNp
  have hZ3 : ⟪F.N 3, Z⟫ = 0 := by rw [real_inner_comm]; exact h.z3
  have h33 : 0 < ⟪F.N 3, F.N 3⟫ :=
    real_inner_self_pos.2 (by intro h0; have y3 := h.y3; rw [h0] at y3; simp at y3; linarith [h.hb])
  have hNp0 : 0 < ⟪Np, Np⟫ := by rw [hNN]; exact h.hq
  have hdet : Minimality.det3 Z Np (F.N 3) ≠ 0 := by
    have hsq : Minimality.det3 Z Np (F.N 3) * Minimality.det3 Z Np (F.N 3) =
        ⟪Z, Z⟫ * ⟪Np, Np⟫ * ⟪F.N 3, F.N 3⟫ := by
      rw [Gen.det3_mul_det3_ortho]
      simp only [h.zNp, h.z3, hZN, hZ3, h3Np, hN3]; ring
    intro h0
    rw [h0] at hsq
    have := mul_pos (mul_pos h.zz hNp0) h33
    linarith
  -- T = (T1/q) Np
  have hTeq : x 2 - x 6 = ((a - G1) / q) • Np := by
    have hW := perp_basis_zero hdet (W := (x 2 - x 6) - ((a - G1) / q) • Np) ?_ ?_ ?_
    · exact sub_eq_zero.1 hW
    · rw [inner_sub_left, real_inner_smul_left, hTZ, hZN]; ring
    · rw [inner_sub_left, real_inner_smul_left, hTP, hNN]; field_simp; ring
    · rw [inner_sub_left, real_inner_smul_left, hT3, hN3]; ring
  -- A = kappa T
  have hAeq : x 4 - x 5 = (A1 / (a - G1)) • (x 2 - x 6) := by
    have hW := perp_basis_zero hdet (W := (x 4 - x 5) - (A1 / (a - G1)) • (x 2 - x 6)) ?_ ?_ ?_
    · exact sub_eq_zero.1 hW
    · rw [inner_sub_left, real_inner_smul_left, hTZ, h.AZ]; ring
    · rw [inner_sub_left, real_inner_smul_left, hTP, h.AP]; field_simp; ring
    · rw [inner_sub_left, real_inner_smul_left, hT3, h.A3]; ring
  have hNT : ⟪x 5 - x 0, x 2 - x 6⟫ = a - G1 := by
    rw [hTeq, real_inner_smul_right, h.NP]; field_simp
  refine ⟨⟨-(A1 / (a - G1)), ?_, ?_⟩, ?_, ?_⟩
  · have : A1 / (a - G1) < 0 := div_neg_of_neg_of_pos h.hA1 hT1
    linarith
  · rw [hAeq, show x 6 - x 2 = -(x 2 - x 6) by abel]; module
  · rw [← haeq, hNT]
    simp only [hTeq, inner_smul_left, real_inner_smul_right, RCLike.conj_to_real, hNN, h.yP]
    field_simp
  · rw [hNT]; exact hT1

/-- the residual branch of the positive sweep: the endpoint with `n8(Z) = 0` (Astra sec. 2). -/
def N8Zero (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ h : ℝ, 0 < h ∧ 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
    ⟪F.N 3, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
    ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ ⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ ≤ 0 ∧
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0

/-- **(3) copl_par**, positive branch of `PgCtx`: split, parallel edge, or the `n8(Z) = 0` endpoint. -/
theorem copl_par_pg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) : Gen.SplitAny F ∨ ParEdge x ∨ N8Zero x F := by
  have hS := PgTieP.sweepFacts_pge' PgAsm.pgYu F C hpos
  obtain ⟨h, hh, hN, h3, hy, hT, hD, h8, hor⟩ := sweep_endpoint_h F (h38_hnl C.hF) hS
  rcases h8.lt_or_eq with h8p | h80
  · have hD0 : ⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 := hor.resolve_right h8p.ne'
    have CD : CoplData x F ((x 3 - x 5) + h • (x 5 - x 0)) :=
      ⟨hS.1 h hh, h8p, hN, hy, hT, hD0, hpos, mn_neg F C hpos, dn_pos48 F C hpos⟩
    rcases lt_trichotomy ⟪F.N 3, x 2 - x 6⟫ 0 with hl | he | hg
    · exact Or.inl (copl_splitN F CD hl)
    · exact Or.inr (Or.inl (copl_T0 F CD he).1)
    · exact Or.inl (copl_splitP F CD hg)
  · exact Or.inr (Or.inr ⟨h, hh, hN, h3, hy, hT, hD, h80.symm⟩)

/-! ## the hand items still open, as named Props, and the leaves -/

/-- sec. 2 (NOT proved here): the `n8(Z) = 0` endpoint of the positive branch closes by a split. -/
def N8ZeroSplit : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → N8Zero x F → Gen.SplitAny F

/-- sec. 3 (NOT proved here): `Orth235` closes by a split or is the parallel edge. -/
def OrthSplitPar : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  Orth235 x F → Gen.SplitAny F ∨ ParEdge x

/-- Astra's residue (13)-(16) (NOT proved here, open): the parallel-edge stratum is empty. -/
def ParRes : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ParEdge x → False

/-- on `PgCtx` either a split closes, or the parallel-edge stratum. -/
theorem pg_split_or_par (h2 : N8ZeroSplit) (h3 : OrthSplitPar) (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (C : PgCtx x F s t) : Gen.SplitAny F ∨ ParEdge x := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := C.hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · rcases copl_par_pg F C hpos with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (h2 x F s t C hpos h)
  · exact h3 x F s t C (PgAsm.pgOrth x F s t C h0.symm)

theorem pg_false (h2 : N8ZeroSplit) (h3 : OrthSplitPar) (hres : ParRes) (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (C : PgCtx x F s t) (hns : ¬ Gen.SplitAny F) : False := by
  rcases pg_split_or_par h2 h3 F C with h | h
  · exact hns h
  · exact hres x F s t C h

/-- root leaf (c1): `H38Res4 ∧ d <= p ∧ strata` (`p = d = 1` excluded: open). -/
theorem c1_leaf (h2 : N8ZeroSplit) (h3 : OrthSplitPar) (hres : ParRes) (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (h : H38Res4 x F s t) (hpd : Yf x 5 0 ≤ Yf x 3 0)
    (h11 : ¬ (Yf x 3 0 = 1 ∧ Yf x 5 0 = 1)) (hns : ¬ Gen.SplitAny F) : False :=
  pg_false h2 h3 hres F (PgAsm.pgCtxOf x F s t h hpd h11) hns

/-- root leaf (f): `FCtx ∧ strata`. -/
theorem f_leaf (h2 : N8ZeroSplit) (h3 : OrthSplitPar) (hres : ParRes) (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (C : A41f2.FCtx x F s t) (hns : ¬ Gen.SplitAny F) : False :=
  pg_false h2 h3 hres F (FEndPg.pgCtx_of_fctx F C (SwOpen.swOpen38 x F s t C)) hns

end Minimality.A48
