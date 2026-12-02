module

public import Minimality.Type24OffOB1J0AsmI

/-!
# Type24OffOB1J0LetG

J0 letter j0res_lac_x6 (LAC with f6 positive; cells UU / UD / DD by the signs of f0, f2; tie x = x7 by facet 7 lex-positive at level 1) and its identities (z5 < z2, f0 <= 0 forces f2 < 0); J0AsmRestI2 = J0AsmRestI minus the letter's region, j0asm_I2 (RISK-OFFOB1-1201 J0 REGIME I RES FACE, J0 LAC X6 REPAIR).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 LAC X6 REPAIR (2026-12-02; nopert229/notes/RISK-OFFOB1-1201.md, section "J0 LAC X6 REPAIR").
The letter `j0res_lac_x6` (LAC view with f6 positive, f0 and f2 free, any t) split into small lemmas:
(a) `j0r2_z52` : z5 < z2 (identity + hD, s <= 1); (b) `j0r2_c4n`, `j0r2_S2neg` : f0 <= 0 forces f2 < 0;
(c) hypothesis `hf` (as in `j0ld_lac_core`) supplies the depth `hb` of facet 1 when f0 is lex-negative;
(d) `j0r2_lf7` : the tie x = x7 is lex-positive (level 1: <N7, x3 - x4> = -f7(x4) > 0).  Three cells by f0, f2. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- (a) identity: `gamma f2(x6) = f2(x4) (gamma - n_{C,2})`, so `gamma - n_{C,2} > 0`. -/
theorem j0r2_gmn (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmGa x - a131nC2 x s := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  have hga := vm_gamma_pos F hc hRA' hd
  have e : F.f 2 (x 2) - F.f 2 (x 4) = vmAl x * (F.f 2 (x 0) - F.f 2 (x 4)) +
      vmBe x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) := vm_expand F hc hRA' hd 2 2
  have r := j0la_R5 F hd 2
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at r
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have g6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have key : vmGa x * F.f 2 (x 6) = F.f 2 (x 4) * (vmGa x - a131nC2 x s) := by
    unfold a131nC2; linear_combination (-1) * e + (-vmBe x) * r
  by_contra hn
  nlinarith [mul_pos hga (neg_pos.2 g6), mul_nonneg (neg_pos.2 g4).le (neg_nonneg.2 (not_lt.1 hn))]

/-- (a) `z5 < z2` at the LAC frame: `alpha + gamma - (s+t-1)/t > 0`, from `Delta_2 > 0`, `s <= 1`. -/
theorem j0r2_z52 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1) :
    (s + t - 1) / t < vmAl x + vmGa x := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hga := vm_gamma_pos F hc hRA.2.2 hd
  have hg := j0r2_gmn F hRA hd
  have hm : 0 < s + t - 1 := by linarith
  rw [div_lt_iff₀ ht0]
  unfold a131nC2 at hg
  by_cases hb : t * vmBe x ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hb), mul_pos ht0 hg]
  · push Not at hb
    nlinarith [mul_pos hm (sub_pos.2 hb), mul_pos ht0 hga, mul_lt_mul_of_pos_left hD ht0]

/-- (b) identity: `-f0(x6) (c4 (gamma - n_{C,2}) - gamma) = -t beta f0(x5) > 0`. -/
theorem j0r2_c4n (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    vmGa x < oblX6 x 4 * (vmGa x - a131nC2 x s) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  have hb := j0la_beta_pos F hc hRA' hd
  have e : F.f 0 (x 2) - F.f 0 (x 4) = vmAl x * (F.f 0 (x 0) - F.f 0 (x 4)) +
      vmBe x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmGa x * (F.f 0 (x 6) - F.f 0 (x 4)) := vm_expand F hc hRA' hd 0 2
  have r := j0la_R5 F hd 0
  have g0 := lac_g0 F
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at e
  rw [F.zero 0 0 (by decide)] at r
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have g5 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have key : (-F.f 0 (x 6)) * (oblX6 x 4 * (vmGa x - a131nC2 x s) - vmGa x) = -(t * vmBe x * F.f 0 (x 5)) := by
    unfold a131nC2
    linear_combination (-1) * e + (-vmBe x) * r + (vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) * g0
  have hp : 0 < -(t * vmBe x * F.f 0 (x 5)) := by nlinarith [mul_pos (mul_pos ht0 hb) (neg_pos.2 g5)]
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 g6.le) (sub_nonneg.2 (not_lt.1 hn))]

/-- (b) `f0 <= 0` (`c4 (A + C) <= A`) forces `f2 < 0`. -/
theorem j0r2_S2neg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (h : oblX6 x 4 * (vmA x + vmC x) - vmA x ≤ 0) :
    vmGa x * vmC x + vmA x * a131nC2 x s < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hga := vm_gamma_pos F hc hRA.2.2 hd
  have hc4 := lac_c4pos F
  have h1 := j0r2_c4n F hRA hd ht0
  by_contra hn
  have hn' : 0 ≤ vmGa x * vmC x + vmA x * a131nC2 x s := not_lt.1 hn
  have e1 : vmA x * (vmGa x - a131nC2 x s) ≤ vmGa x * (vmA x + vmC x) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 hc4.le, mul_lt_mul_of_pos_left h1 hA,
    mul_nonneg hga.le (neg_nonneg.2 h), mul_nonneg hc4.le (mul_pos hga hC).le]

/-- (d) facet 7 is lex-positive for `x >= x7` (the tie is lex-positive at level 1). -/
theorem j0r2_lf7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hx7 : vmC x * (vmBe x + vmGa x - 1) ≤ vmAl x * vmA x) :
    LexPos3 ⟪F.N 7, lacU x⟫ ⟪F.N 7, x 3 - x 4⟫ ⟪F.N 7, x 0 - x 4⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hd
  have e := j0la_n7 F hc hRA hd
  have g4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rcases hx7.lt_or_eq with h | h
  · left; exact lac_f7 F hc hRA hd h
  · right
    have nC : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
      rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
    have key : vmAl x * (vmC x * ⟪F.N 7, x 0 - x 4⟫ + vmA x * ⟪F.N 7, x 6 - x 4⟫) = 0 := by
      rw [nC, F.inner_sub]
      linear_combination vmC x * e + F.f 7 (x 4) * h
    have z : vmC x * ⟪F.N 7, x 0 - x 4⟫ + vmA x * ⟪F.N 7, x 6 - x 4⟫ = 0 := by
      rcases mul_eq_zero.1 key with h' | h'
      · exact absurd h' hal.ne'
      · exact h'
    refine ⟨lac_zero F z, Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith

/-- facet 2 lex-positive when `gamma C + A n_{C,2} >= 0`, `s <= 1` (tie: level 1 is `(s-1) f2(x4) >= 0`). -/
theorem j0r2_lf2U (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : s ≤ 1) (h : 0 ≤ vmGa x * vmC x + vmA x * a131nC2 x s) :
    LexPos3 ⟪F.N 2, lacU x⟫ ⟪F.N 2, x 3 - x 4⟫ ⟪F.N 2, x 0 - x 4⟫ := by
  have hga := vm_gamma_pos F hc hRA hd
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hphi := lac_phi2 F hc hRA hd
  rcases h.lt_or_eq with h | h
  · exact j0ld_lf2U F hc hRA hd h
  · right
    refine ⟨lac_zero F ?_, ?_⟩
    · have : vmGa x * (vmC x * ⟪F.N 2, x 0 - x 4⟫ + vmA x * ⟪F.N 2, x 6 - x 4⟫) = 0 := by
        rw [hphi, ← h]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hga.ne'
      · exact h
    · rcases hs1.lt_or_eq with hl | hl
      · left; rw [lac_nB2 F hd]; nlinarith [mul_pos (sub_pos.2 hl) (neg_pos.2 g4)]
      · right; exact ⟨by rw [lac_nB2 F hd, hl]; ring, lac_nA2 F⟩

/-- Cell f0 +, f2 +, f6 +, f7 +: rim `0 5 3 6`. -/
theorem j0r2_cellUU (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (l0 : LexPos3 ⟪F.N 0, lacU x⟫ ⟪F.N 0, x 3 - x 4⟫ ⟪F.N 0, x 0 - x 4⟫)
    (l2 : LexPos3 ⟪F.N 2, lacU x⟫ ⟪F.N 2, x 3 - x 4⟫ ⟪F.N 2, x 0 - x 4⟫)
    (l6 : LexPos3 ⟪F.N 6, lacU x⟫ ⟪F.N 6, x 3 - x 4⟫ ⟪F.N 6, x 0 - x 4⟫)
    (l7 : LexPos3 ⟪F.N 7, lacU x⟫ ⟪F.N 7, x 3 - x 4⟫ ⟪F.N 7, x 0 - x 4⟫)
    (l60 : LexLt3 (lexZ F lacL (lacFr x) 6) (lexZ F lacL (lacFr x) 0))
    (l36 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 6))
    (l35 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 5)) : Gen.LexAny F :=
  lexAny_of_view F lacL (lacFr x) lacR6
    ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
    [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos),
      (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨lac_f1 F, lac_f3 F, lac_f5 F h4, lac_f8 F, lac_f4 F⟩ []
    trivial [(0, true), (2, true), (6, true), (7, true)] ⟨l0, l2, l6, l7⟩
    [[(3, 6)], [(3, 5)], [(6, 0)]] ⟨l36, l35, l60⟩ (by decide)

/-- Cell f0 +, f2 -, f6 +, f7 +: rim `0 2 5 3 6`. -/
theorem j0r2_cellUD (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (l0 : LexPos3 ⟪F.N 0, lacU x⟫ ⟪F.N 0, x 3 - x 4⟫ ⟪F.N 0, x 0 - x 4⟫)
    (l2 : LexPos3 (-⟪F.N 2, lacU x⟫) (-⟪F.N 2, x 3 - x 4⟫) (-⟪F.N 2, x 0 - x 4⟫))
    (l6 : LexPos3 ⟪F.N 6, lacU x⟫ ⟪F.N 6, x 3 - x 4⟫ ⟪F.N 6, x 0 - x 4⟫)
    (l7 : LexPos3 ⟪F.N 7, lacU x⟫ ⟪F.N 7, x 3 - x 4⟫ ⟪F.N 7, x 0 - x 4⟫)
    (l60 : LexLt3 (lexZ F lacL (lacFr x) 6) (lexZ F lacL (lacFr x) 0))
    (l36 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 6))
    (l35 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 5))
    (l52 : LexLt3 (lexZ F lacL (lacFr x) 5) (lexZ F lacL (lacFr x) 2)) : Gen.LexAny F :=
  lexAny_of_view F lacL (lacFr x) lacR4
    ({0, 1, 5, 6, 7} : Finset (Fin 9)) ({2, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos),
      (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨lac_f1 F, lac_f3 F, lac_f5 F h4, lac_f8 F, lac_f4 F⟩ []
    trivial [(0, true), (2, false), (6, true), (7, true)] ⟨l0, l2, l6, l7⟩
    [[(3, 5)], [(3, 6)], [(6, 0)], [(0, 2), (5, 2)]] ⟨l35, l36, l60, Or.inr l52⟩ (by decide)

/-- Cell f0 -, f2 -, f6 +, f7 +: rim `0 1 2 5 3 6`. -/
theorem j0r2_cellDD (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (l0 : LexPos3 (-⟪F.N 0, lacU x⟫) (-⟪F.N 0, x 3 - x 4⟫) (-⟪F.N 0, x 0 - x 4⟫))
    (l2 : LexPos3 (-⟪F.N 2, lacU x⟫) (-⟪F.N 2, x 3 - x 4⟫) (-⟪F.N 2, x 0 - x 4⟫))
    (l6 : LexPos3 ⟪F.N 6, lacU x⟫ ⟪F.N 6, x 3 - x 4⟫ ⟪F.N 6, x 0 - x 4⟫)
    (l7 : LexPos3 ⟪F.N 7, lacU x⟫ ⟪F.N 7, x 3 - x 4⟫ ⟪F.N 7, x 0 - x 4⟫)
    (l60 : LexLt3 (lexZ F lacL (lacFr x) 6) (lexZ F lacL (lacFr x) 0))
    (l36 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 6))
    (l35 : LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 5))
    (l01 : LexLt3 (lexZ F lacL (lacFr x) 0) (lexZ F lacL (lacFr x) 1))
    (l52 : LexLt3 (lexZ F lacL (lacFr x) 5) (lexZ F lacL (lacFr x) 2)) : Gen.LexAny F :=
  lexAny_of_view F lacL (lacFr x) lacR2
    ({1, 5, 6, 7} : Finset (Fin 9)) ({0, 2, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos),
      (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨lac_f1 F, lac_f3 F, lac_f5 F h4, lac_f8 F, lac_f4 F⟩ []
    trivial [(0, false), (2, false), (6, true), (7, true)] ⟨l0, l2, l6, l7⟩
    [[(3, 5)], [(3, 6)], [(6, 0)], [(0, 1), (2, 1)], [(1, 2), (5, 2)]]
    ⟨l35, l36, l60, Or.inl l01, Or.inr l52⟩ (by decide)

/-- The repaired letter: LAC view with `f6` positive (mirror of `lac_lf6`), `x >= x7`, any `t`, `f0`, `f2` free.
Added to the Stub letter: `hD`, `hs1` (regime I) and `hf` (as in `j0ld_lac_core`: `f0 > 0` or the depth `hb`). -/
theorem j0res_lac_x6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1)
    (hx7 : vmC x * (vmBe x + vmGa x - 1) ≤ vmAl x * vmA x)
    (hx6 : 0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t)
    (hf : 0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have hga := vm_gamma_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l60, l36, -, l35⟩ := j0ld_lex4 F I hA hC hal hga ht0 hm
  have l6 := (lac_lf6 F hc hRA' hd hm).1 hx6
  have l7 := j0r2_lf7 F hc hRA' hd hx7
  have l52 : LexLt3 (lexZ F lacL (lacFr x) 5) (lexZ F lacL (lacFr x) 2) := by
    obtain ⟨-, -, -, z5, -⟩ := lac_z I hA hC ht0
    have h52 := j0r2_z52 F hRA hd ht0 hst hD hs1
    rw [lac_lt, z5, lac_z2]; left; linarith
  have hphi := lac_phi0 F
  have hv : oblX6 x 4 * (vmA x + vmC x) - vmA x = oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x := by ring
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  by_cases hv0 : 0 < oblX6 x 4 * (vmA x + vmC x) - vmA x
  · have l0 := lac_lf0U F hv0
    by_cases h2 : 0 ≤ vmGa x * vmC x + vmA x * a131nC2 x s
    · exact j0r2_cellUU F h4 l0 (j0r2_lf2U F hc hRA' hd hs1 h2) l6 l7 l60 l36 l35
    · exact j0r2_cellUD F h4 l0 (lac_lf2D F hc hRA' hd (Or.inl (not_le.1 h2))) l6 l7 l60 l36 l35 l52
  · have hv1 := not_lt.1 hv0
    have l2 := lac_lf2D F hc hRA' hd (Or.inl (j0r2_S2neg F hRA hd ht0 hv1))
    have hb : oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5 := by
      rcases hf with h' | h'
      · exact absurd h' (by rw [← hv]; exact not_lt.2 hv1)
      · exact h'
    have hR1 : ∀ (_ : LexPos3 (-⟪F.N 0, lacU x⟫) (-⟪F.N 0, x 3 - x 4⟫) (-⟪F.N 0, x 0 - x 4⟫)),
        Gen.LexAny F := fun l0 =>
      j0r2_cellDD F h4 l0 l2 l6 l7 l60 l36 l35
        (j0ld_lex01w F hc hRA' I hA hB hC (lac_b1pos F hc hRA' hd) ht0 (j0ld_z1w F hc hRA' hd hb)) l52
    have hup : ∀ (_ : LexPos3 ⟪F.N 0, lacU x⟫ ⟪F.N 0, x 3 - x 4⟫ ⟪F.N 0, x 0 - x 4⟫), Gen.LexAny F :=
      fun l0 => j0r2_cellUD F h4 l0 l2 l6 l7 l60 l36 l35 l52
    rcases lt_trichotomy (oblX6 x 4 * (vmA x + vmC x) - vmA x) 0 with h | h | h
    · refine hR1 (Or.inl ?_)
      have : ⟪F.N 0, lacU x⟫ < 0 := lac_neg F (N := F.N 0) (by rw [hphi]; nlinarith)
      linarith
    · have hU0 : ⟪F.N 0, lacU x⟫ = 0 := lac_zero F (by rw [hphi, h]; ring)
      have hA0 : 0 < ⟪F.N 0, x 0 - x 4⟫ := by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith
      rcases lt_trichotomy ⟪F.N 0, x 3 - x 4⟫ 0 with hb' | hb' | hb'
      · exact hR1 (Or.inr ⟨by rw [hU0]; ring, Or.inl (by linarith)⟩)
      · exact hup (Or.inr ⟨hU0, Or.inr ⟨hb', hA0⟩⟩)
      · exact hup (Or.inr ⟨hU0, Or.inl hb'⟩)
    · exact absurd h hv0

/-- Regime I residue after `j0res_lac_x6` (the `hf` clause is as in `j0ld_lac_core`; the tie `x = x7` is kept in the `<=`). -/
def J0AsmRestI2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J0AsmRestI F s t ∧
  ¬ (vmC x * (vmBe x + vmGa x - 1) ≤ vmAl x * vmA x ∧
     0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t ∧
     (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5))

theorem j0asm_I2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1) :
    Gen.LexAny F ∨ J0AsmRestI2 F s t := by
  rcases j0asm_I F hRA hd hs ht0 hst h4 h5 hD hs1 with h | h
  · exact Or.inl h
  · by_cases hq : vmC x * (vmBe x + vmGa x - 1) ≤ vmAl x * vmA x ∧
        0 ≤ (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t ∧
        (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5)
    · exact Or.inl (j0res_lac_x6 F hRA hd ht0 hst h4 hD hs1 hq.1 hq.2.1 hq.2.2)
    · exact Or.inr ⟨h, hq⟩

end Minimality.T24.OSpec
