module

public import Minimality.OffBandT2Res8
public import Minimality.OffBandT2X0Close
public import Minimality.Type24ViewCell

@[expose] public section

/-!
# s660: the f4 tie of T2 (`x2 - x5 = be (x6 - x4)`) by the view `(fr0, x3 - x0, x3 - x0)`

`fr0 = -f0(x6) (x4 - x0) + f0(x4) (x6 - x0)` is the line of the planes `012` and `046` (facets 0 and 4 edge-on).
On the parallel stratum every facet sign of `fr0` is forced (`be > 0` from facet 3, `f0 x4 < f0 x6` from facet 0
at `x5`, `t > 1` for facet 6), the cell has `U = {2, 3, 6}` and rim `0 2 3 4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res9

open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Res7

section View

variable {x : Fin 7 → ℝ³}

/-- Level 0 of the f4-tie view: the line of the planes `012` and `046`. -/
noncomputable def frF4 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-F.f 0 (x 6)) • (x 4 - x 0) + (F.f 0 (x 4)) • (x 6 - x 0)

/-- The f4-tie view `(fr0, x3 - x0, x3 - x0)`. -/
def levF4 : Fin 3 → Lev := ![.free, .pair 3 0, .pair 3 0]

private theorem frF4_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, frF4 F⟫ = -F.f 0 (x 6) * (F.f k (x 4) - F.f k (x 0)) +
      F.f 0 (x 4) * (F.f k (x 6) - F.f k (x 0)) := by
  unfold frF4
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

private theorem par_app (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) (k : Fin 9) :
    F.f k (x 2) - F.f k (x 5) = be * (F.f k (x 6) - F.f k (x 4)) := by
  have := congrArg (fun w => ⟪F.N k, w⟫) hpar
  simpa only [real_inner_smul_right, F.inner_sub] using this

theorem x3_app (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) :
    F.f k (x 3) - F.f k (x 0) = s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
  have := congrArg (fun w => ⟪F.N k, w⟫) hx3
  simpa only [inner_add_right, real_inner_smul_right, F.inner_sub] using this

/-- `be > 0` (facet 3 = `0345`). -/
private theorem par_be_pos (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) : 0 < be := by
  have a := par_app F hpar 3
  rw [F.zero 3 5 (by decide), F.zero 3 4 (by decide)] at a
  have n2 := F.neg 3 2 (by decide)
  have n6 := F.neg 3 6 (by decide)
  by_contra h; push Not at h
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h n6.le]

/-- `f0 x4 < f0 x6` (facet 0 = `012` at `x5`). -/
theorem par_A (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) :
    F.f 0 (x 4) < F.f 0 (x 6) := by
  have hbe := par_be_pos F hpar
  have a := par_app F hpar 0
  rw [F.zero 0 2 (by decide)] at a
  have n5 := F.neg 0 5 (by decide)
  by_contra h; push Not at h
  linarith only [mul_nonneg hbe.le (sub_nonneg.2 h), a, n5, hbe, h]

theorem par_perp {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) (hbe : 0 < be) {B : ℝ³}
    (h : ⟪x 5 - x 2, B⟫ = 0) : ⟪x 6 - x 4, B⟫ = 0 := by
  have e : be * ⟪x 6 - x 4, B⟫ = 0 := by
    rw [← real_inner_smul_left, ← hpar, ← neg_sub (x 5) (x 2), inner_neg_left, h, neg_zero]
  rcases mul_eq_zero.1 e with h1 | h1
  · exact absurd h1 hbe.ne'
  · exact h1

/-! ### Facet signs of level 0 -/

private theorem f4v0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, frF4 F⟫ = 0 := by
  rw [frF4_inner, F.zero 0 0 (by decide)]; ring

theorem f4v1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, frF4 F⟫ < 0 := by
  rw [frF4_inner, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
  have n4 := F.neg 1 4 (by decide)
  have a6 := F.neg 0 6 (by decide)
  nlinarith [mul_pos (neg_pos.2 a6) (neg_pos.2 n4)]

private theorem f4v2 (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) :
    0 < ⟪F.N 2, frF4 F⟫ := by
  have hbe := par_be_pos F hpar
  have hA := par_A F hpar
  have a := par_app F hpar 2
  rw [F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at a
  have e : F.f 2 (x 6) = F.f 2 (x 4) := by
    have : be * (F.f 2 (x 6) - F.f 2 (x 4)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hbe.ne'
    · linarith
  rw [frF4_inner, F.zero 2 0 (by decide), e]
  have n := F.neg 2 4 (by decide)
  linarith only [mul_pos_of_neg_of_neg n (sub_neg.2 hA), n, hA]

private theorem f4v3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, frF4 F⟫ := by
  rw [frF4_inner, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
  have n6 := F.neg 3 6 (by decide)
  have a4 := F.neg 0 4 (by decide)
  nlinarith [mul_pos_of_neg_of_neg a4 n6]

private theorem f4v4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, frF4 F⟫ = 0 := by
  rw [frF4_inner, F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring

private theorem f4v5 (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) :
    ⟪F.N 5, frF4 F⟫ < 0 := by
  have hA := par_A F hpar
  rw [frF4_inner, F.zero 5 6 (by decide)]
  have n4 := F.neg 5 4 (by decide)
  have n0 := F.neg 5 0 (by decide)
  have a6 := F.neg 0 6 (by decide)
  linarith only [mul_pos (neg_pos.2 a6) (neg_pos.2 n4), mul_pos (sub_pos.2 hA) (neg_pos.2 n0), a6,
    n4, hA, n0]

private theorem f4v6 (F : S0xFac 9 s0x_S24 x) {be s t : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (ht : 1 < t) :
    0 < ⟪F.N 6, frF4 F⟫ := by
  have hbe := par_be_pos F hpar
  have hA := par_A F hpar
  have a := par_app F hpar 6
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at a
  have e : F.f 6 (x 6) = F.f 6 (x 4) := by
    have : be * (F.f 6 (x 6) - F.f 6 (x 4)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hbe.ne'
    · linarith
  have b := x3_app F hx3 6
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at b
  have n4 := F.neg 6 4 (by decide)
  have key : (s + t - 1) * (F.f 6 (x 4) - F.f 6 (x 0)) = (t - 1) * F.f 6 (x 4) := by
    linear_combination -b
  have hneg : F.f 6 (x 4) - F.f 6 (x 0) < 0 := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (show 0 ≤ s + t - 1 by linarith) h,
      mul_pos (show 0 < t - 1 by linarith) (neg_pos.2 n4), hst, ht, b, h, n4]
  rw [frF4_inner, e]
  linarith only [mul_pos_of_neg_of_neg hneg (sub_neg.2 hA), hneg, hA]

private theorem f4v7 (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) :
    ⟪F.N 7, frF4 F⟫ < 0 := by
  have hA := par_A F hpar
  rw [frF4_inner, F.zero 7 6 (by decide)]
  have n4 := F.neg 7 4 (by decide)
  have n0 := F.neg 7 0 (by decide)
  have a6 := F.neg 0 6 (by decide)
  linarith only [mul_pos (neg_pos.2 a6) (neg_pos.2 n4), mul_pos (sub_pos.2 hA) (neg_pos.2 n0), a6,
    n4, hA, n0]

private theorem f4v8 (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) :
    ⟪F.N 8, frF4 F⟫ < 0 := by
  have hA := par_A F hpar
  rw [frF4_inner, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  have n0 := F.neg 8 0 (by decide)
  linarith only [mul_pos (sub_pos.2 hA) (neg_pos.2 n0), hA, n0]

/-! ### The view lemma -/

/-- **Core**: on the parallel stratum `x2 - x5 = be (x6 - x4)` with `s + t > 1`, `t > 1`, the f4-tie view closes
as soon as `z3 < z4` and the rim `0 2 3 4` is not two-peaked (`z2 < z0 ∨ z2 < z3 ∨ z4 < z0`). -/
private theorem lexAny_of_f4tie_core (F : S0xFac 9 s0x_S24 x) {be s t : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (ht : 1 < t)
    (hz34 : ⟪x 3, frF4 F⟫ < ⟪x 4, frF4 F⟫)
    (hrim : ⟪x 2, frF4 F⟫ < ⟪x 0, frF4 F⟫ ∨ ⟪x 2, frF4 F⟫ < ⟪x 3, frF4 F⟫ ∨
      ⟪x 4, frF4 F⟫ < ⟪x 0, frF4 F⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levF4 ![frF4 F, 0, 0]
    [[[(0, 0, .zero)]], [[(1, 0, .neg)]], [[(2, 0, .pos)]], [[(3, 0, .pos)]], [[(4, 0, .zero)]],
      [[(5, 0, .neg)]], [[(6, 0, .pos)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨f4v0 F, f4v1 F, f4v2 F hpar, f4v3 F, f4v4 F, f4v5 F hpar, f4v6 F hpar hx3 hst ht, f4v7 F hpar, f4v8 F hpar⟩
    [[(3, 4, 0, .neg)], [(2, 0, 0, .neg), (2, 3, 0, .neg), (4, 0, 0, .neg)]] ⟨hz34, hrim⟩
    [] trivial [] trivial (by decide)

/-- `z3 < z4` from `h0 < h4` (depths along `x3 - x4`) on the `52` tie `⟪x5 - x2, x3 - x4⟫ = 0`. -/
private theorem z34_of (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (h52 : ⟪x 5 - x 2, x 3 - x 4⟫ = 0) (hh : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫) :
    ⟪x 3, frF4 F⟫ < ⟪x 4, frF4 F⟫ := by
  have hbe := par_be_pos F hpar
  have hA := par_A F hpar
  have hQ := par_perp hpar hbe h52
  have hP : 0 < ⟪x 4 - x 0, x 3 - x 4⟫ := by rw [inner_sub_left]; linarith
  have e1 : ⟪x 3, frF4 F⟫ - ⟪x 4, frF4 F⟫ =
      -F.f 0 (x 6) * ⟪x 4 - x 0, x 3 - x 4⟫ + F.f 0 (x 4) * ⟪x 6 - x 0, x 3 - x 4⟫ := by
    rw [← inner_sub_left, real_inner_comm, frF4, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪x 6 - x 0, x 3 - x 4⟫ = ⟪x 6 - x 4, x 3 - x 4⟫ + ⟪x 4 - x 0, x 3 - x 4⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e2, hQ] at e1
  linarith only [mul_pos (sub_pos.2 hA) hP, e1, hA, hP]

/-- `z4 < z0` on the `52` pins (`x5 - x2 ⟂ x4 - x0`): `⟪x4 - x0, fr0⟫ = (f0 x4 - f0 x6) |x4 - x0|²`. -/
private theorem z40_of (F : S0xFac 9 s0x_S24 x) {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (hD : ⟪x 5 - x 2, x 4 - x 0⟫ = 0) : ⟪x 4, frF4 F⟫ < ⟪x 0, frF4 F⟫ := by
  have hbe := par_be_pos F hpar
  have hA := par_A F hpar
  have hQ := par_perp hpar hbe hD
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hP : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (4 : Fin 7) ≠ 0)))
  have e1 : ⟪x 4, frF4 F⟫ - ⟪x 0, frF4 F⟫ =
      -F.f 0 (x 6) * ⟪x 4 - x 0, x 4 - x 0⟫ + F.f 0 (x 4) * ⟪x 6 - x 0, x 4 - x 0⟫ := by
    rw [← inner_sub_left, real_inner_comm, frF4, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e2, hQ] at e1
  linarith only [mul_pos (sub_pos.2 hA) hP, e1, hA, hP]

/-- **(1) f4-tie view**: parallel stratum, `s + t > 1`, `t > 1`, `h0 < h4`, the `52` tie and the rim letter. -/
theorem lexAny_of_f4tie (F : S0xFac 9 s0x_S24 x) {be s t : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (ht : 1 < t)
    (hh : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫) (h52 : ⟪x 5 - x 2, x 3 - x 4⟫ = 0)
    (hrim : ⟪x 2, frF4 F⟫ < ⟪x 0, frF4 F⟫ ∨ ⟪x 2, frF4 F⟫ < ⟪x 3, frF4 F⟫ ∨
      ⟪x 4, frF4 F⟫ < ⟪x 0, frF4 F⟫) :
    Gen.LexAny F :=
  lexAny_of_f4tie_core F hpar hx3 hst ht (z34_of F hpar h52 hh) hrim

/-- **(2) J52 form**: with the second pin `⟪x5 - x2, x4 - x0⟫ = 0` the rim letter holds (`z4 < z0`). -/
private theorem lexAny_of_f4tie_J52 (F : S0xFac 9 s0x_S24 x) {be s t : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (ht : 1 < t)
    (hh : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫) (h52 : ⟪x 5 - x 2, x 3 - x 4⟫ = 0)
    (hD : ⟪x 5 - x 2, x 4 - x 0⟫ = 0) : Gen.LexAny F :=
  lexAny_of_f4tie F hpar hx3 hst ht hh h52 (Or.inr (Or.inr (z40_of F hpar hD)))

/-! ### (3) The J piece on the f4 tie -/

/-- Rim `rimP0 = 6 4 0 5 2` on the `64 / 52` pins: `4 < 0 < 5` at level 1 makes it robustly unimodal. -/
private theorem j0_pure0 (b d h : Fin 7 → ℝ) (e1 : b 6 = b 4) (e2 : d 6 = d 4) (hh6 : h 6 < h 4)
    (h40 : b 4 < b 0) (h05 : b 0 < b 5) (e3 : b 5 = b 2) (e4 : d 5 = d 2) (hh2 : h 2 < h 5)
    (c62 : LexLt3 (b 6, d 6, h 6) (b 2, d 2, h 2) ∨ LexLt3 (b 2, d 2, h 2) (b 6, d 6, h 6)) :
    RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) :=
  robUniLex_of_cnf (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i)))
    [[(0, 1)], [(1, 2)], [(2, 3)], [(4, 3)], [(0, 4), (4, 0)]]
    ⟨lex3_of_3 e1 e2 hh6, lex3_of_1 h40, lex3_of_1 h05, lex3_of_3 e3.symm e4.symm hh2, c62⟩ (by decide)

/-- **(3) J piece on the f4 tie**: `ResJ0b`'s adjacent pair with `¬ J0TiltOK`, the f4 tie, Tail (`hE`), off the
boundary `h0 = h4`. -/
private theorem lexAny_f4tie_J (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h4 : F.f 4 (x 5) = F.f 4 (x 2)) (hE : 0 < ⟪F.N 4, x 2 - x 3⟫)
    (hA : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))
    (hh0 : ⟪x 0, x 3 - x 4⟫ ≠ ⟪x 4, x 3 - x 4⟫) : Gen.LexAny F := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨al, be, hd⟩ := t2_decomp F ht hdec hσ
  obtain ⟨hbe, -, hal4, h43⟩ := t2_signs F hd
  have hal : al = 0 := by
    rw [h4, sub_self] at hal4
    rcases mul_eq_zero.1 hal4 with h | h
    · exact h
    · exact absurd h h43.ne
  have hpar : x 2 - x 5 = be • (x 6 - x 4) := by rw [hd, hal, zero_smul, zero_add]
  have ht1 : 1 < t := by
    have a := x3_app F hdec 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at a
    rw [F.inner_sub] at hE
    have n := F.neg 4 2 (by decide)
    have e : F.f 4 (x 3) = t * F.f 4 (x 2) := by rw [← h4]; linarith
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 n.le), hE, e, hc, n]
  obtain ⟨hUB, hUD⟩ : ⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0 := by
    rcases j0b_adj_pairs F hdec hs ht hA hNT with ⟨h1, h2⟩ | h
    · have e : x 5 - x 2 = (-be) • (x 6 - x 4) := by rw [neg_smul, ← hpar, neg_sub]
      rw [e, real_inner_smul_left, real_inner_smul_left, h1, h2]
      exact ⟨mul_zero _, mul_zero _⟩
    · exact h
  have hnB := par_perp hpar hbe hUB
  have hnD := par_perp hpar hbe hUD
  have hh : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ := by
    rcases lt_or_gt_of_ne hh0 with h | h
    · exact h
    exfalso
    rcases le_or_gt ⟪x 5, x 3 - x 4⟫ ⟪x 0, x 3 - x 4⟫ with h5 | h5
    · have hB : ⟪x 3 - x 4, x 3 - x 4⟫ =
          (s - 1) * ⟪x 4 - x 0, x 3 - x 4⟫ + t * ⟪x 5 - x 0, x 3 - x 4⟫ := by
        calc ⟪x 3 - x 4, x 3 - x 4⟫ = ⟪(s - 1) • (x 4 - x 0) + t • (x 5 - x 0), x 3 - x 4⟫ := by
              rw [← sub34_eq hdec]
          _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [inner_sub_left, inner_sub_left, inner_sub_left] at hB
      have b34 := b34_lt F
      linarith only [mul_pos (show 0 < s - 1 by linarith) (show 0 < ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ by linarith),
        mul_nonneg ht.le (show 0 ≤ ⟪x 0, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ by linarith), hs, h, hB,
        b34, ht, h5]
    · obtain ⟨hN4, hN5, -⟩ := spa5r_N3facts F
      have hb64 : ⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by rw [inner_sub_left] at hnB; linarith
      have hd64 : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by rw [inner_sub_left] at hnD; linarith
      have hb52 : ⟪x 5, x 3 - x 4⟫ = ⟪x 2, x 3 - x 4⟫ := by rw [inner_sub_left] at hUB; linarith
      have hd52 : ⟪x 5, x 4 - x 0⟫ = ⟪x 2, x 4 - x 0⟫ := by rw [inner_sub_left] at hUD; linarith
      have c62 := lex3_total (a := ⟪x 6, x 3 - x 4⟫) (b := ⟪x 6, x 4 - x 0⟫) (c := ⟪x 6, F.N 3⟫)
        (a' := ⟪x 2, x 3 - x 4⟫) (b' := ⟪x 2, x 4 - x 0⟫) (c' := ⟪x 2, F.N 3⟫) (by
          rintro ⟨e1, e2, e3⟩
          have h26b : ⟪x 2 - x 6, x 3 - x 4⟫ = 0 := by rw [inner_sub_left]; linarith
          have h26d : ⟪x 2 - x 6, x 4 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
          have h26e := perpB hdec ht.ne' h26b h26d
          have hw := perp_smul (adjK F) h26d h26e hN4 hN5
          have h0 : ⟪x 2 - x 6, F.N 3⟫ = 0 := by rw [inner_sub_left]; linarith
          rw [h0, zero_div, zero_smul] at hw
          exact hinj.ne (by decide : (2 : Fin 7) ≠ 6) (sub_eq_zero.1 hw))
      exact hNT ((tilt_pure_iff F _ _ (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫)
        (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
        (Or.inl (j0_pure0 (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫)
          hb64 hd64 (h64_lt F) h h5 hb52 hd52 (h25_lt F) c62)))
  exact lexAny_of_f4tie_J52 F hpar hdec (by linarith) ht1 hh hUB hUD

end View

/-! ## (4) Residual9 and the wiring -/

section Res9
open Minimality.OffBandWlog Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res8
  Minimality.OffBandT2Cert Minimality.T24.TailCerts Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.TailWire
  Minimality.OffBandT2Wire Minimality.OffBandT2Free Minimality.T24.ResidueRows Minimality.OffBandT2Signs
  Minimality.MidAssembly Minimality.T24.Corner Minimality.T24.ChamberAssembly
  Minimality.OffBandT2Assemble Minimality.OffBandT2Res4 Minimality.OffBandT2Res5

/-- `OffBandT2Residual8` with the Q45 disjunct's `(f4 tie ∨ J52Tie)` replaced by
`((f4 tie ∧ (ResB2T ∨ h0 = h4)) ∨ J52Tie)` (on the f4 tie only the B piece and the J boundary `h0 = h4` remain), and the
`tauB = 0` disjunct shrunk to `Q45HalfPred ∨ p = a` (the rest closed by `x0_close_all`). -/
def OffBandT2Residual9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      ((OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∧
          (T24.Q45HalfPred F ∨ frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0)) ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 ∧
          0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t ∧ kOm x < 0 ∧ 1 < s ∧
          ((F.f 4 (x 5) = F.f 4 (x 2) ∧ (ResB2T x s ∨ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫)) ∨
            J52Tie x) ∧
          (ResB2T x s ∨
            (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
              ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))))) → ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual8_of_residual9 (h : OffBandT2Residual9) : OffBandT2Residual8 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  rcases hQ with ⟨hτ0, -⟩ | ⟨hQ, hSp, hap, hτp, hk, hs1, hX, hR⟩
  · by_cases hn : T24.Q45HalfPred F
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl ⟨hτ0, Or.inl hn⟩) hNR
    by_cases hpa : frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl ⟨hτ0, Or.inr hpa⟩) hNR
    exact (OffBandT2X0Close.x0_close_all x F s t hdom hT hL hLD hg' hst hσ hτ0 hn hpa hNR).elim
  by_cases hY : (F.f 4 (x 5) = F.f 4 (x 2) ∧ (ResB2T x s ∨ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫)) ∨
      J52Tie x
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
      (Or.inr ⟨hQ, hSp, hap, hτp, hk, hs1, hY, hR⟩) hNR
  obtain ⟨hY1, hJ⟩ := not_or.1 hY
  have h4t : F.f 4 (x 5) = F.f 4 (x 2) := hX.resolve_right hJ
  have hnB : ¬ (ResB2T x s ∨ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫) := fun hc => hY1 ⟨h4t, hc⟩
  rcases hR with hB | ⟨-, hA, hNT⟩
  · exact (hnB (Or.inl hB)).elim
  have C := tailCtx_of hdom hT
  have hσ' : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
  exact absurd (T24.EM.isRupert_of_lexAny F
    (lexAny_f4tie_J F C.hx3 hs1 C.ht hσ' h4t C.hE hA hNT (fun e => hnB (Or.inr e)))) hNR

end Res9

end Minimality.OffBandT2Res9
