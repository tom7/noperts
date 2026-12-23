module

public import Minimality.Type24OffOB1SpineA1
public import Minimality.Type24ViewGen
public import Minimality.M4Type24

/-!
# Type 24 off-`OB1`: the A116 closer of the spine locus A1 `T` (job A1T-LEAN, Carbon A116 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (Q116, A116 CHECK).  On the wall `a5 = 1` (frame at vertex `1`, `x3 = x0 + s e4 + t e5`)
with `a4 > 1`, `s <= 1`, `s + t > 1` and the brackets `B1 : a4 c3 < a3 c4`, `B3 : a4 b5 > a5 b4`, `B4 : a5 c4 > a4 c5`
(`A1TBase`), one of two metric-free lex views closes:

* `a1t_w2`: `W2 = (x1 - x2, x0 - x1, x6 - x1)`, rim `0 1 6 4`, when `G02 > 0` or `G26 > 0` (`G_ij = <g_i, g_j>`,
  `g0 = x0 - x1`, `g2 = x2 - x1`, `g6 = x6 - x1`).  The facet signs are `f3 x1 < f3 x2`, `f4 x2 < f4 x1`,
  `f8 x1 < f8 x2` (`a1t_f3`, `a1t_f4`, `a1t_f8`; Steps 1.1) and the rim is the pair of CNF clauses of Step 2.1
  (`a1t_step21`) and of `G02 > 0 ∨ G26 > 0`;
* `a1t_w6`: `W6 = (x1 - x6, x0 - x1, x2 - x1)`, when `G02 <= 0`, `G26 <= 0` (so `G06 > 0` off `OB1`) and the tie
  `<x2 - x6, x5 - x0> = 0`: the `g6`-depths are `z'2 <= 0 = z'1 < z'0 < z'5 < min (z'3, z'4)` (Step 2.2, `a1t_gen`),
  rim `0 1 2 5 3 4` or `0 1 2 3 4` according to the lex sign of facet `235` (`a1t_lexPos3_or_neg`);
* `a1t_lexAny`: the combination.  Not needed (and not assumed): Tie 2, the sign of `kJ`, `a3 b5 > a5 b3`, `CbarIn`,
  and Carbon's `z4`-conditions of `U2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell
  Minimality.T24.ViewGen

namespace Minimality.T24.OSpec


variable {x : Fin 7 → ℝ³}

/-- The region of the spine locus `A1 T` that the closing views use (frame at vertex 1,
`x3 = x0 + s e4 + t e5`, `a_v = oblX0 x v`, ...): `a5 = 1`, `a4 > 1`, `s ≤ 1`, `s + t > 1`, and the brackets
`B1 : a4 c3 < a3 c4`, `B3 : a4 b5 > a5 b4`, `B4 : a5 c4 > a4 c5`. -/
structure A1TBase (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)
  hs : 0 < s
  ht : 0 < t
  hst : 1 < s + t
  hs1 : s ≤ 1
  h5 : oblX0 x 5 = 1
  h4 : 1 < oblX0 x 4
  b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0
  b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4
  b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5

/-- Coordinates of `x 3` from the decomposition. -/
private theorem a1t_coords {s t : ℝ} (L : A1TBase x s t) :
    oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) ∧ oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧
      oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have hD := det24_ne_of_oblX0_eq_one L.h5
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [L.hdec]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hb := Type24.oblX2_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX6_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0, L.h5] at ha
  rw [Type24.oblX2_zero] at hb
  rw [Type24.oblX6_zero] at hc
  exact ⟨by rw [ha]; ring, by rw [hb]; ring, by rw [hc]; ring⟩

theorem a1t_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ 0 < oblX2 x 5 ∧ 0 < oblX6 x 5 := by
  have T := type24OfFac F
  exact ⟨T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide),
    T.X2_pos (v := 5) (by decide), T.X6_pos (v := 5) (by decide)⟩

/-- The bracket combination `b5 c4 - b4 c5 > 0` from `B3`, `B4`. -/
private theorem a1t_K {a4 b4 c4 b5 c5 : ℝ} (hb5 : 0 < b5) (hc5 : 0 < c5) (b3 : 0 < a4 * b5 - 1 * b4)
    (b4' : 0 < 1 * c4 - a4 * c5) : 0 < c4 * b5 - b4 * c5 := by
  nlinarith [mul_pos hb5 b4', mul_pos hc5 b3]

theorem a1t_K' {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) :
    0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  obtain ⟨-, -, hb5, hc5⟩ := a1t_pos F
  have b3 := L.b3
  have b4 := L.b4
  rw [L.h5] at b3 b4
  exact a1t_K hb5 hc5 b3 b4

/-- Facet `0435`: `f3 x1 < f3 x2` and `f3 x6 < f3 x1`. -/
theorem a1t_f3 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) :
    F.f 3 (x 1) < F.f 3 (x 2) ∧ F.f 3 (x 6) < F.f 3 (x 1) := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  have hK := a1t_K' F L
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  have n1 := F.neg 3 1 (by decide)
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide), L.h5] at e5
  have key : (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * (F.f 3 (x 2) - F.f 3 (x 1)) =
      oblX6 x 5 * (oblX0 x 4 - 1) * (-F.f 3 (x 1)) := by
    linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
  have hr : 0 < oblX6 x 5 * (oblX0 x 4 - 1) * (-F.f 3 (x 1)) :=
    mul_pos (mul_pos hc5 (sub_pos.2 L.h4)) (neg_pos.2 n1)
  have hp2 : 0 < F.f 3 (x 2) - F.f 3 (x 1) := by
    rw [← key] at hr; exact (mul_pos_iff_of_pos_left hK).1 hr
  refine ⟨by linarith, ?_⟩
  by_contra hh
  push Not at hh
  linarith only [mul_nonneg hc5.le (sub_nonneg.2 hh), mul_pos hb5 hp2, e5, hc5, hh, hb5, hp2]

/-- Facet `046`: `f4 x2 < f4 x1`. -/
private theorem a1t_f4 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) :
    F.f 4 (x 2) < F.f 4 (x 1) := by
  obtain ⟨hb4, hc4, -, -⟩ := a1t_pos F
  have e4 := fac_eval F 4 4
  have n1 := F.neg 4 1 (by decide)
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  by_contra hh
  push Not at hh
  linarith only [mul_nonneg hb4.le (sub_nonneg.2 hh),
    mul_pos (by linarith [L.h4] : 0 < oblX0 x 4 + oblX6 x 4 - 1)
    (neg_pos.2 n1), hc4, e4,
    hb4, hh, n1]

/-- Facet `025`: `f2 x6 < f2 x1`. -/
theorem a1t_f2 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) :
    F.f 2 (x 6) < F.f 2 (x 1) := by
  obtain ⟨-, -, hb5, hc5⟩ := a1t_pos F
  have e5 := fac_eval F 2 5
  have n1 := F.neg 2 1 (by decide)
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide), L.h5] at e5
  by_contra hh
  push Not at hh
  linarith only [mul_nonneg hc5.le (sub_nonneg.2 hh), mul_pos hb5 (neg_pos.2 n1), e5, hc5, hh, hb5,
    n1]

/-- Facet `346`: `f8 x1 < f8 x2`. -/
private theorem a1t_f8 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) :
    F.f 8 (x 1) < F.f 8 (x 2) := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  obtain ⟨ha3, hb3, hc3⟩ := a1t_coords L
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  have n1 := F.neg 8 1 (by decide)
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have b1 := L.b1
  have b3 := L.b3
  rw [L.h5] at b3
  rw [ha3, hc3] at b1
  rw [ha3, hb3, hc3] at e3
  have key : (oblX0 x 4 * (s * oblX2 x 4 + t * oblX2 x 5) - (1 + s * (oblX0 x 4 - 1)) * oblX2 x 4) *
      (F.f 8 (x 2) - F.f 8 (x 1)) =
      ((oblX0 x 4 - (1 + s * (oblX0 x 4 - 1))) +
        ((1 + s * (oblX0 x 4 - 1)) * oblX6 x 4 - oblX0 x 4 * (s * oblX6 x 4 + t * oblX6 x 5))) *
        (-F.f 8 (x 1)) := by
    linear_combination (1 + s * (oblX0 x 4 - 1)) * e4 - oblX0 x 4 * e3
  have hA : 0 < oblX0 x 4 * (s * oblX2 x 4 + t * oblX2 x 5) - (1 + s * (oblX0 x 4 - 1)) * oblX2 x 4 := by
    linarith only [mul_pos L.ht b3, mul_pos (sub_pos.2 L.hst) hb4, b3, hb4]
  have hB : 0 < (oblX0 x 4 - (1 + s * (oblX0 x 4 - 1))) +
        ((1 + s * (oblX0 x 4 - 1)) * oblX6 x 4 - oblX0 x 4 * (s * oblX6 x 4 + t * oblX6 x 5)) := by
    have : 0 ≤ oblX0 x 4 - (1 + s * (oblX0 x 4 - 1)) := by
      linarith only [mul_nonneg (sub_nonneg.2 L.hs1) (sub_pos.2 L.h4).le]
    linarith
  have hr := mul_pos hB (neg_pos.2 n1)
  rw [← key] at hr
  have := (mul_pos_iff_of_pos_left hA).1 hr
  linarith

/-- The depth along `x1 - w` is minus the coordinate along `w - x1`. -/
private theorem a1t_depth (p q r : ℝ³) : ⟪p, q - r⟫ = ⟪q, q - r⟫ - ⟪p - q, r - q⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring


def a1tRim2 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
def a1tU2 : Finset (Fin 9) := {1, 4}
def a1tDn2 : Finset (Fin 9) := {0, 2, 3, 5, 6, 7, 8}
def a1tRim6 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
def a1tU6 : Finset (Fin 9) := {0, 2, 3}
def a1tDn6 : Finset (Fin 9) := {1, 4, 5, 6, 7, 8}
def a1tRim5 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def a1tU5 : Finset (Fin 9) := {0, 2, 3, 6}
def a1tDn5 : Finset (Fin 9) := {1, 4, 5, 7, 8}

/-- **Step 2.1** (pure): `min (G02, G26) < max (0, z4)` for `z4 = a4 G02 + b4 G22 + c4 G26`. -/
theorem a1t_step21 {a4 b4 c4 G02 G22 G26 : ℝ} (ha4 : 1 < a4) (hb4 : 0 < b4) (hc4 : 0 < c4)
    (hG22 : 0 < G22) :
    G02 < 0 ∨ G02 < a4 * G02 + b4 * G22 + c4 * G26 ∨ G26 < 0 ∨ G26 < a4 * G02 + b4 * G22 + c4 * G26 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  nlinarith only [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℝ) ≤ a4),
    mul_nonneg (sub_nonneg.2 h4) hc4.le, mul_pos hb4 hG22,
    mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ a4), ha4, h2, hb4, hG22, h1, hc4, h3]

/-- A strict first-level comparison of two vertices in a view `(x1 - xj, ., .)`. -/
theorem a1t_lex_of (F : S0xFac 9 s0x_S24 x) (j : Fin 7) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³)
    (hL : L 0 = .pair 1 j) (v w : Fin 7) (h : ⟪x w - x 1, x j - x 1⟫ < ⟪x v - x 1, x j - x 1⟫) :
    LexLt3 (lexZ F L fr v) (lexZ F L fr w) := by
  apply lexLt3_of_lt
  show ⟪x v, (L 0).vec F (fr 0)⟫ < ⟪x w, (L 0).vec F (fr 0)⟫
  rw [hL]
  simp only [Lev.vec]
  rw [a1t_depth (x v) (x 1) (x j), a1t_depth (x w) (x 1) (x j)]
  linarith

/-- **View `W2 = (x1 - x2, x0 - x1, x6 - x1)`** closes when `G02 > 0` or `G26 > 0`: rim `0 1 6 4`. -/
theorem a1t_w2 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t)
    (hU : 0 < ⟪x 0 - x 1, x 2 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫) : Gen.LexAny F := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  have f3 := (a1t_f3 F L).1
  have f4 := a1t_f4 F L
  have f8 := a1t_f8 F L
  have hG22 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have z4 : ⟪x 4 - x 1, x 2 - x 1⟫ = oblX0 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ + oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [inner_rep F 4 (x 2 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  have hB := a1t_step21 L.h4 hb4 hc4 hG22 (G02 := ⟪x 0 - x 1, x 2 - x 1⟫) (G26 := ⟪x 2 - x 1, x 6 - x 1⟫)
  rw [← z4] at hB
  have z6 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hl := a1t_lex_of F 2 ![.pair 1 2, .pair 0 1, .pair 6 1] ![0, 0, 0] rfl
  refine lexAny_of_view F ![.pair 1 2, .pair 0 1, .pair 6 1] ![0, 0, 0] a1tRim2 a1tU2 a1tDn2
    [(3, 0, .neg), (4, 0, .pos), (8, 0, .neg)] ⟨?_, ?_, ?_⟩ [] trivial [] trivial
    [[(0, 1), (0, 4), (6, 1), (6, 4)], [(1, 0), (4, 0), (1, 6), (4, 6)]] ⟨?_, ?_⟩ (by decide)
  · show ⟪F.N 3, x 1 - x 2⟫ < 0
    rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 4, x 1 - x 2⟫
    rw [F.inner_sub]; linarith
  · show ⟪F.N 8, x 1 - x 2⟫ < 0
    rw [F.inner_sub]; linarith
  · rcases hU with h | h
    · exact Or.inl (hl 0 1 (by simpa using h))
    · exact Or.inr (Or.inr (Or.inl (hl 6 1 (by rw [z6]; simpa using h))))
  · rcases hB with h | h | h | h
    · exact Or.inl (hl 1 0 (by simpa using h))
    · exact Or.inr (Or.inl (hl 4 0 h))
    · exact Or.inr (Or.inr (Or.inl (hl 1 6 (by rw [z6]; simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (hl 4 6 (by rw [z6]; exact h))))


/-- **Step 2.2, one vertex** (pure): the `g6`-depth of `(a, b, c)` exceeds that of `x5`. -/
theorem a1t_gen {a b c b5 c5 G06 G26 G66 E : ℝ} (hG06 : 0 < G06) (hG26 : G26 ≤ 0) (hE : 0 < E)
    (hc5 : 0 < c5) (hEq : E = b5 * G26 + c5 * G66) (ha : 1 < a) (hc : c5 < c)
    (hbk : 0 ≤ b5 * c - b * c5) : G06 + E < a * G06 + b * G26 + c * G66 := by
  have key : c5 * (a * G06 + b * G26 + c * G66 - (G06 + E)) =
      (a - 1) * c5 * G06 + (c - c5) * E + (b5 * c - b * c5) * (-G26) := by
    linear_combination (-c) * hEq
  have hr : 0 < (a - 1) * c5 * G06 + (c - c5) * E + (b5 * c - b * c5) * (-G26) := by
    have h1 := mul_pos (mul_pos (sub_pos.2 ha) hc5) hG06
    have h2 := mul_pos (sub_pos.2 hc) hE
    have h3 := mul_nonneg hbk (neg_nonneg.2 hG26)
    linarith
  rw [← key] at hr
  have := (mul_pos_iff_of_pos_left hc5).1 hr
  linarith

theorem a1t_lexPos3_or_neg {a b c : ℝ} (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · right; exact Or.inl (by linarith)
  · rcases lt_trichotomy b 0 with h' | h' | h'
    · right; exact Or.inr ⟨by rw [h]; simp, Or.inl (by linarith)⟩
    · left; exact Or.inr ⟨h, Or.inr ⟨h', hc⟩⟩
    · left; exact Or.inr ⟨h, Or.inl h'⟩
  · left; exact Or.inl h

/-- **View `W6 = (x1 - x6, x0 - x1, x2 - x1)`** closes when `G02 ≤ 0`, `G26 ≤ 0` (so `G06 > 0` off `OB1`),
with the tie `<x2 - x6, x5 - x0> = 0`: rim `0 1 2 5 3 4` or `0 1 2 3 4`, decided by the lex sign of facet `235`. -/
theorem a1t_w6 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) (hO : ¬ H24K.SAT.OB1 x)
    (tie : ⟪x 2 - x 6, x 5 - x 0⟫ = 0) (h02 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (h26 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) : Gen.LexAny F := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  obtain ⟨ha3, hb3, hc3⟩ := a1t_coords L
  have f2 := a1t_f2 F L
  have f3 := (a1t_f3 F L).2
  have hK := a1t_K' F L
  have hG06 : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ := by
    by_contra hh
    push Not at hh
    exact hO ⟨h02, hh, h26⟩
  -- the tie and `E = <x5 - x0, x6 - x1> > 0`
  have e5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
  have hE5 : ⟪x 5 - x 0, x 5 - x 0⟫ = oblX2 x 5 * ⟪x 2 - x 1, x 5 - x 0⟫ + oblX6 x 5 * ⟪x 6 - x 1, x 5 - x 0⟫ := by
    have := inner_rep F 5 (x 5 - x 0)
    rw [L.h5] at this
    have e : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1
    rw [e, this]
    ring
  have hE6 : ⟪x 5 - x 0, x 6 - x 1⟫ = oblX2 x 5 * ⟪x 2 - x 1, x 6 - x 1⟫ + oblX6 x 5 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have := inner_rep F 5 (x 6 - x 1)
    rw [L.h5] at this
    rw [e5, inner_sub_left, this]
    ring
  have tie' : ⟪x 2 - x 1, x 5 - x 0⟫ = ⟪x 6 - x 1, x 5 - x 0⟫ := by
    have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left] at tie
    linarith
  have hE : 0 < ⟪x 5 - x 0, x 6 - x 1⟫ := by
    have hpos : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
    rw [hE5, tie', real_inner_comm (x 5 - x 0) (x 6 - x 1)] at hpos
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg (add_pos hb5 hc5).le (neg_nonneg.2 hh), hpos, hb5, hc5, hh]
  have hEq := hE6
  have zp : ∀ v, ⟪x v - x 1, x 6 - x 1⟫ = oblX0 x v * ⟪x 0 - x 1, x 6 - x 1⟫ +
      oblX2 x v * ⟪x 2 - x 1, x 6 - x 1⟫ + oblX6 x v * ⟪x 6 - x 1, x 6 - x 1⟫ := fun v => inner_rep F v (x 6 - x 1)
  have hz5 : ⟪x 5 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ + ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [zp 5, hE6, L.h5]; ring
  have hc4' : oblX6 x 5 < oblX6 x 4 := by
    have b4 := L.b4
    rw [L.h5] at b4
    linarith only [mul_pos hc5 (sub_pos.2 L.h4), b4, hc5]
  have g4 := a1t_gen (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) hG06 h26 hE hc5 hEq L.h4 hc4'
    (by linarith only [hK])
  have g3 := a1t_gen (a := oblX0 x 3) (b := oblX2 x 3) (c := oblX6 x 3) hG06 h26 hE hc5 hEq
    (by rw [ha3]; linarith only [mul_pos L.hs (sub_pos.2 L.h4)])
    (by rw [hc3]; linarith only [mul_pos L.hs (sub_pos.2 hc4'), mul_pos (sub_pos.2 L.hst) hc5, hc4', hc5])
    (by rw [hb3, hc3]; linarith only [mul_pos L.hs hK, hK])
  rw [← zp 4] at g4
  rw [← zp 3] at g3
  rw [← hz5] at g4 g3
  have hl := a1t_lex_of F 6 ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] rfl
  have hn6 : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have z0 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 5 - x 1, x 6 - x 1⟫ := by rw [hz5]; linarith
  have a5 : ⟪x 5 - x 1, x 6 - x 1⟫ < ⟪x 3 - x 1, x 6 - x 1⟫ := g3
  have a54 : ⟪x 5 - x 1, x 6 - x 1⟫ < ⟪x 4 - x 1, x 6 - x 1⟫ := g4
  have l01 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 0)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 1) := hl 0 1 (by simpa using hG06)
  have l02 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 0)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 2) := hl 0 2 (by linarith)
  have l50 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 5)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 0) := hl 5 0 z0
  have l35 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 3)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 5) := hl 3 5 a5
  have l45 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 4)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 5) := hl 4 5 a54
  have l30 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 3)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 0) := hl 3 0 (by linarith)
  have l40 : LexLt3 (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 4)
      (lexZ F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] 0) := hl 4 0 (by linarith)
  have f2' : 0 < ⟪F.N 2, x 1 - x 6⟫ := by rw [F.inner_sub]; linarith
  have f3' : 0 < ⟪F.N 3, x 1 - x 6⟫ := by rw [F.inner_sub]; linarith
  rcases a1t_lexPos3_or_neg (a := ⟪F.N 6, x 1 - x 6⟫) (b := ⟪F.N 6, x 0 - x 1⟫) hn6 with h6 | h6
  · exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim5 a1tU5 a1tDn5
      [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, true)] h6
      [[(0, 1)], [(0, 2)], [(3, 0)], [(4, 0)]] ⟨l01, l02, l30, l40⟩ (by decide)
  · exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim6 a1tU6 a1tDn6
      [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, false)] h6
      [[(0, 1)], [(0, 2)], [(5, 0)], [(3, 5)], [(4, 5)]] ⟨l01, l02, l50, l35, l45⟩ (by decide)

/-- **A116 closer.**  On the spine locus `A1 T` (`a5 = 1`, ...) off `OB1`, with the tie `<x2 - x6, x5 - x0> = 0`,
the view `W2` or `W6` is a lex cell. -/
theorem a1t_lexAny {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1TBase x s t) (hO : ¬ H24K.SAT.OB1 x)
    (tie : ⟪x 2 - x 6, x 5 - x 0⟫ = 0) : Gen.LexAny F := by
  by_cases h : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0
  · exact a1t_w6 F L hO tie h.1 h.2
  · refine a1t_w2 F L ?_
    by_contra hh
    push Not at hh
    exact h hh


/-! ### Satisfiable instances of the pure lemmas -/

example : (0:ℝ) < 3 * 2 - 1 * 1 :=
  a1t_K (a4 := 2) (b4 := 1) (c4 := 3) (b5 := 2) (c5 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : True := by
  have := a1t_step21 (a4 := (2:ℝ)) (b4 := 1) (c4 := 1) (G02 := -1) (G22 := 1) (G26 := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  trivial

example : (1:ℝ) + 2 < 2 * 1 + 0 * -1 + 2 * 3 :=
  a1t_gen (a := 2) (b := 0) (c := 2) (b5 := 1) (c5 := 1) (G06 := 1) (G26 := -1) (G66 := 3) (E := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : LexPos3 (1:ℝ) 0 1 ∨ LexPos3 (-1:ℝ) (-0) (-1) := a1t_lexPos3_or_neg (by norm_num)

end Minimality.T24.OSpec
