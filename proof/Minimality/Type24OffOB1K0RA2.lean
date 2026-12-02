module

public import Minimality.Type24OffOB1K0QA

/-!
# Type24OffOB1K0RA2

Right-angle chord-64 residue (nopert229 notes/RISK-OFFOB1-1201.md RA RESIDUE 2): lexAny_of_ra2_QP (c3 = c4 = 1 corner, Q vector with +e_A at level 2, metric-free depth chain), lexAny_of_ra2_P23b (edge view lex(x2 - x3, -e_A, +e_B), f1 > 0 with depth conditions hA, hB), and lexAny_of_ra2_P23a_w (P23a WEAKENED: takes six rim-alternation clauses as hypotheses; the Sonnet attempt reports an exact counterexample to the unweakened rim certificate, check pending). (workflow lean-batch: sonnet PARTIAL x2; landed by hand.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}


def qpL : Fin 3 → Lev := ![.free, .pair 0 4, .pair 3 4]
def qpRim : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
example : cycOK qpRim ({0, 1, 2, 3, 4} : Finset (Fin 9)) ({5, 6, 7, 8} : Finset (Fin 9)) = true := by
  unfold qpRim; decide

theorem ra2_L (a b c d e f : ℝ) (h : a < d) : LexLt3 (a, b, c) (d, e, f) := by
  unfold LexLt3 LexPos3; dsimp only; left; linarith

theorem ra2_f0 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) (hc4 : oblX6 x 4 = 1) :
    ⟪F.N 0, qU x⟫ = 0 := by
  have e3 := fac_eval F 0 3
  have e4 := fac_eval F 0 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide), hc3] at e3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide), hc4] at e4
  rw [qa_pair]
  have : F.f 0 (x 3) - F.f 0 (x 4) = 0 := by linarith
  have h2 : F.f 0 (x 6) - F.f 0 (x 4) = 0 := by linarith
  rw [this, h2]; ring


def p23L : Fin 3 → Lev := ![.pair 2 3, .pair 4 0, .pair 3 4]
def p23Rim4 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
example : cycOK p23Rim4 ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9)) = true := by
  unfold p23Rim4; decide


def p23Rim5 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
example : cycOK p23Rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9)) = true := by
  unfold p23Rim5; decide

/-- Oblique coordinates of `x 3` over the frame at `x 1`, with their sign facts from the facets. -/
theorem ra2_pfacts (F : S0xFac 9 s0x_S24 x) (hf1 : ⟪F.N 1, x 2 - x 3⟫ < 0) :
    0 < oblX0 x 3 ∧ 0 < oblX2 x 3 ∧ 0 < oblX6 x 3 ∧ oblX2 x 3 < 1 ∧ 1 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 := by
  have e5 := fac_eval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have e1 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e1
  have e0 := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e0
  have e7 := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e7
  have n53 := F.neg 5 3 (by decide); have n50 := F.neg 5 0 (by decide)
  have n12 := F.neg 1 2 (by decide); have n13 := F.neg 1 3 (by decide)
  have n06 := F.neg 0 6 (by decide); have n03 := F.neg 0 3 (by decide)
  have n71 := F.neg 7 1 (by decide); have n70 := F.neg 7 0 (by decide)
  have h1 := F.inner_sub 1 2 3
  rw [h1] at hf1
  have a0 : 0 < oblX0 x 3 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h n50.le]
  have a2 : 0 < oblX2 x 3 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h n12.le]
  have a6 : 0 < oblX6 x 3 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h n06.le]
  refine ⟨a0, a2, a6, ?_, ?_⟩
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 n12.le)]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 n71.le), mul_pos a0 (mul_pos (neg_pos.2 n70) (neg_pos.2 n71))]

theorem ra2_rel (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3, x 2 - x 3⟫ - ⟪x 1, x 2 - x 3⟫ =
      oblX0 x 3 * (⟪x 0, x 2 - x 3⟫ - ⟪x 1, x 2 - x 3⟫) + oblX2 x 3 * (⟪x 2, x 2 - x 3⟫ - ⟪x 1, x 2 - x 3⟫) +
        oblX6 x 3 * (⟪x 6, x 2 - x 3⟫ - ⟪x 1, x 2 - x 3⟫) := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪w, x 2 - x 3⟫) h1
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at e
  linarith

theorem ra2_S9 (p0 p2 p6 z0 z1 z2 z3 z6 : ℝ) (hp0 : 0 < p0) (hp2 : 0 < p2) (hp6 : 0 < p6) (hp2' : p2 < 1)
    (hs : 1 < p0 + p2 + p6) (hrel : z3 - z1 = p0 * (z0 - z1) + p2 * (z2 - z1) + p6 * (z6 - z1)) (h23 : z3 < z2) :
    z0 < z1 ∨ z0 < z3 ∨ z6 < z1 ∨ z6 < z3 := by
  by_contra hn; push Not at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  rcases le_or_gt p0 (1 - p2) with h | h
  · nlinarith [mul_nonneg hp0.le (sub_nonneg.2 n2), mul_nonneg (show 0 ≤ p0 + p2 + p6 - 1 by linarith) (sub_nonneg.2 n3),
      mul_nonneg (show 0 ≤ 1 - p2 - p0 by linarith) (sub_nonneg.2 n4), mul_pos hp2 (sub_pos.2 h23)]
  · nlinarith [mul_nonneg (show 0 ≤ p0 - (1 - p2) by linarith) (sub_nonneg.2 n1), mul_nonneg (show 0 ≤ 1 - p2 by linarith) (sub_nonneg.2 n2),
      mul_nonneg hp6.le (sub_nonneg.2 n3), mul_pos hp2 (sub_pos.2 h23)]

theorem ra2_S2 (p0 p2 p6 z0 z1 z2 z3 z5 z6 : ℝ) (hp0 : 0 < p0) (hp2 : 0 < p2) (hp6 : 0 < p6) (hp2' : p2 < 1)
    (hs : 1 < p0 + p2 + p6) (hrel : z3 - z1 = p0 * (z0 - z1) + p2 * (z2 - z1) + p6 * (z6 - z1)) (h23 : z3 < z2)
    (hz : z5 < z0) : z6 < z1 ∨ z6 < z3 ∨ z5 < z1 ∨ z5 < z3 := by
  by_contra hn; push Not at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  rcases le_or_gt (1 - p2 - p6) 0 with h | h
  · nlinarith [mul_nonneg (show 0 ≤ p2 + p6 - 1 by linarith) (sub_nonneg.2 n1), mul_nonneg (show 0 ≤ 1 - p2 by linarith) (sub_nonneg.2 n2),
      mul_nonneg hp0.le (sub_nonneg.2 n3), mul_pos hp2 (sub_pos.2 h23), mul_pos hp0 (sub_pos.2 hz)]
  · nlinarith [mul_nonneg hp6.le (sub_nonneg.2 n2), mul_nonneg (show 0 ≤ p0 - (1 - p2 - p6) by linarith) (sub_nonneg.2 n3),
      mul_nonneg h.le (sub_nonneg.2 n4), mul_pos hp2 (sub_pos.2 h23), mul_pos hp0 (sub_pos.2 hz)]


/-- WEAKENED (ra2_P23a_w): `lexAny_of_ra2_P23a` with six rim-alternation clauses of the 5-cycle
`0,1,6,3,5` (strict level-1 depth comparisons) as extra hypotheses; `z5 < z0` is `hz50`.  The clauses `Ca, Cb, Cc`
(two literals) imply the alternation tests S1, S3, S5, S10; `S2, S7, S9` are the other three; the tests S4, S6, S8
follow from `hz50`. -/
theorem lexAny_of_ra2_P23a_w (F : S0xFac 9 s0x_S24 x)
    (hf4 : ⟪F.N 4, x 2 - x 3⟫ < 0) (hf1 : ⟪F.N 1, x 2 - x 3⟫ < 0)
    (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (hg7 : 0 < ⟪F.N 7, x 4 - x 0⟫)
    (hz50 : ⟪x 5 - x 0, x 2 - x 3⟫ < 0)
    (hCa : ⟪x 3 - x 6, x 2 - x 3⟫ < 0 ∨ ⟪x 3 - x 5, x 2 - x 3⟫ < 0)
    (hCb : ⟪x 3 - x 1, x 2 - x 3⟫ < 0 ∨ ⟪x 3 - x 5, x 2 - x 3⟫ < 0)
    (hCc : ⟪x 3 - x 0, x 2 - x 3⟫ < 0 ∨ ⟪x 3 - x 6, x 2 - x 3⟫ < 0)
    (hS7 : ⟪x 0 - x 1, x 2 - x 3⟫ < 0 ∨ ⟪x 0 - x 5, x 2 - x 3⟫ < 0 ∨ ⟪x 6 - x 1, x 2 - x 3⟫ < 0 ∨ ⟪x 6 - x 5, x 2 - x 3⟫ < 0) :
    Gen.LexAny F := by
  have key : ∀ a b : Fin 7, ⟪x a - x b, x 2 - x 3⟫ < 0 → LexLt3 (lexZ F p23L (fun _ => 0) a) (lexZ F p23L (fun _ => 0) b) := by
    intro a b h; rw [inner_sub_left] at h; exact ra2_L _ _ _ _ _ _ (show ⟪x a, x 2 - x 3⟫ < ⟪x b, x 2 - x 3⟫ by linarith)
  have hu : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have h23 : ⟪x 3, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ := by rw [inner_sub_left] at hu; linarith
  have hz' : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by rw [inner_sub_left] at hz50; linarith
  have lt : ∀ a b : Fin 7, ⟪x a, x 2 - x 3⟫ < ⟪x b, x 2 - x 3⟫ → LexLt3 (lexZ F p23L (fun _ => 0) a) (lexZ F p23L (fun _ => 0) b) :=
    fun a b h => ra2_L _ _ _ _ _ _ h
  obtain ⟨a0, a2, a6, a2', asum⟩ := ra2_pfacts F hf1
  have rel := ra2_rel F
  have hS2 := ra2_S2 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) ⟪x 0, x 2 - x 3⟫ ⟪x 1, x 2 - x 3⟫ ⟪x 2, x 2 - x 3⟫
    ⟪x 3, x 2 - x 3⟫ ⟪x 5, x 2 - x 3⟫ ⟪x 6, x 2 - x 3⟫ a0 a2 a6 a2' asum rel h23 hz'
  have hS9 := ra2_S9 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) ⟪x 0, x 2 - x 3⟫ ⟪x 1, x 2 - x 3⟫ ⟪x 2, x 2 - x 3⟫
    ⟪x 3, x 2 - x 3⟫ ⟪x 6, x 2 - x 3⟫ a0 a2 a6 a2' asum rel h23
  have c50 : LexLt3 (lexZ F p23L (fun _ => 0) 5) (lexZ F p23L (fun _ => 0) 0) := key _ _ hz50
  exact lexAny_of_view F p23L (fun _ => 0) p23Rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, .neg), (4, 0, .neg), (6, 1, .pos), (7, 1, .pos)]
    ⟨hf1, hf4, hg6, hg7⟩ [] trivial [] trivial
    [[(5, 0)], [(3, 6), (3, 5)], [(3, 1), (3, 5)], [(3, 0), (3, 6)], [(6, 1), (6, 3), (5, 1), (5, 3)], [(0, 1), (0, 5), (6, 1), (6, 5)], [(0, 1), (0, 3), (6, 1), (6, 3)]]
    ⟨c50,
     by rcases hCa with h | h
        exacts [Or.inl (key _ _ h), Or.inr ((key _ _ h))],
     by rcases hCb with h | h
        exacts [Or.inl (key _ _ h), Or.inr ((key _ _ h))],
     by rcases hCc with h | h
        exacts [Or.inl (key _ _ h), Or.inr ((key _ _ h))],
     by rcases hS2 with h | h | h | h
        exacts [Or.inl (lt _ _ h), Or.inr (Or.inl (lt _ _ h)), Or.inr (Or.inr (Or.inl (lt _ _ h))), Or.inr (Or.inr (Or.inr ((lt _ _ h))))],
     by rcases hS7 with h | h | h | h
        exacts [Or.inl (key _ _ h), Or.inr (Or.inl (key _ _ h)), Or.inr (Or.inr (Or.inl (key _ _ h))), Or.inr (Or.inr (Or.inr ((key _ _ h))))],
     by rcases hS9 with h | h | h | h
        exacts [Or.inl (lt _ _ h), Or.inr (Or.inl (lt _ _ h)), Or.inr (Or.inr (Or.inl (lt _ _ h))), Or.inr (Or.inr (Or.inr ((lt _ _ h))))]⟩ (by decide +kernel)

theorem lexAny_of_ra2_P23b (F : S0xFac 9 s0x_S24 x)
    (hf4 : ⟪F.N 4, x 2 - x 3⟫ < 0) (hf1 : 0 < ⟪F.N 1, x 2 - x 3⟫)
    (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (hg7 : 0 < ⟪F.N 7, x 4 - x 0⟫)
    (hA : ⟪x 6 - x 0, x 2 - x 3⟫ < 0 ∨ ⟪x 6 - x 3, x 2 - x 3⟫ < 0 ∨ ⟪x 5 - x 0, x 2 - x 3⟫ < 0 ∨ ⟪x 5 - x 3, x 2 - x 3⟫ < 0)
    (hB : ⟪x 0 - x 6, x 2 - x 3⟫ < 0 ∨ ⟪x 0 - x 5, x 2 - x 3⟫ < 0 ∨ ⟪x 3 - x 6, x 2 - x 3⟫ < 0 ∨ ⟪x 3 - x 5, x 2 - x 3⟫ < 0) :
    Gen.LexAny F := by
  have key : ∀ a b : Fin 7, ⟪x a - x b, x 2 - x 3⟫ < 0 ↔ ⟪x a, x 2 - x 3⟫ < ⟪x b, x 2 - x 3⟫ := by
    intro a b; rw [inner_sub_left]; constructor <;> intro h <;> linarith
  have lt : ∀ a b : Fin 7, ⟪x a, x 2 - x 3⟫ < ⟪x b, x 2 - x 3⟫ → LexLt3 (lexZ F p23L (fun _ => 0) a) (lexZ F p23L (fun _ => 0) b) :=
    fun a b h => ra2_L _ _ _ _ _ _ h
  have hA' : ⟪x 6, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ ∨ ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 5, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by
    simp only [key] at hA; exact hA
  have hB' : ⟪x 0, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ ∨ ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∨ ⟪x 3, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ ∨ ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
    simp only [key] at hB; exact hB
  exact lexAny_of_view F p23L (fun _ => 0) p23Rim4 ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
    [(1, 0, .pos), (4, 0, .neg), (6, 1, .pos), (7, 1, .pos)]
    ⟨hf1, hf4, hg6, hg7⟩ [] trivial [] trivial
    [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]]
    ⟨by rcases hA' with h | h | h | h
        exacts [Or.inl (lt _ _ h), Or.inr (Or.inl (lt _ _ h)), Or.inr (Or.inr (Or.inl (lt _ _ h))), Or.inr (Or.inr (Or.inr (lt _ _ h)))],
     by rcases hB' with h | h | h | h
        exacts [Or.inl (lt _ _ h), Or.inr (Or.inl (lt _ _ h)), Or.inr (Or.inr (Or.inl (lt _ _ h))), Or.inr (Or.inr (Or.inr (lt _ _ h)))]⟩ (by decide)

/-- General form of `lexAny_of_ra2_QP`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_ra2_QP_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc3 : oblX6 x 3 = 1)
    (hc4 : oblX6 x 4 = 1)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h3 : 0 < ⟪F.N 3, qU x⟫)
    (h4 : 0 < ⟪F.N 4, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (h7 : ⟪F.N 7, qU x⟫ < 0)
    (hz21 : ⟪x 2 - x 1, qU x⟫ < 0)
    (hz25 : ⟪x 2 - x 5, qU x⟫ < 0)
    (hz13 : ⟪x 1 - x 3, qU x⟫ < 0)
    (hz53 : ⟪x 5 - x 3, qU x⟫ < 0)
    : Gen.LexAny F := by
  obtain ⟨o0, o3, o6, o2, oC, oBC⟩ := qa_orth F hc hRA hdec
  have s3 : ⟪x 3, qU x⟫ - ⟪x 4, qU x⟫ = -1 := by rw [← inner_sub_left]; exact o3
  have s6 : ⟪x 6, qU x⟫ - ⟪x 4, qU x⟫ = -1 := by rw [← inner_sub_left]; exact o6
  have a25 := hz25; have a21 := hz21; have a13 := hz13; have a53 := hz53
  rw [inner_sub_left] at a25 a21 a13 a53
  have d25 : ⟪x 2, qU x⟫ < ⟪x 5, qU x⟫ := by linarith
  have d53 : ⟪x 5, qU x⟫ < ⟪x 3, qU x⟫ := by linarith
  have d34 : ⟪x 3, qU x⟫ < ⟪x 4, qU x⟫ := by linarith
  have d21 : ⟪x 2, qU x⟫ < ⟪x 1, qU x⟫ := by linarith
  have d16 : ⟪x 1, qU x⟫ < ⟪x 6, qU x⟫ := by linarith
  have d64 : ⟪x 6, qU x⟫ < ⟪x 4, qU x⟫ := by linarith
  exact lexAny_of_view F qpL (qFr x) qpRim ({0, 1, 2, 3, 4} : Finset (Fin 9)) ({5, 6, 7, 8} : Finset (Fin 9))
    [(0, 0, .zero), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero)]
    ⟨ra2_f0 F hc3 hc4, h1, h2, h3, h4, h5, h6, h7, qa_f8 F⟩
    [] trivial [] trivial [[(2, 5)], [(5, 3)], [(3, 4)], [(2, 1)], [(1, 6)], [(6, 4)]]
    ⟨ra2_L _ _ _ _ _ _ d25, ra2_L _ _ _ _ _ _ d53, ra2_L _ _ _ _ _ _ d34, ra2_L _ _ _ _ _ _ d21,
     ra2_L _ _ _ _ _ _ d16, ra2_L _ _ _ _ _ _ d64⟩ (by decide)

theorem lexAny_of_ra2_QP (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hc3 : oblX6 x 3 = 1) (hc4 : oblX6 x 4 = 1)
    (h1 : 0 < ⟪F.N 1, qU x⟫) (h2 : 0 < ⟪F.N 2, qU x⟫) (h3 : 0 < ⟪F.N 3, qU x⟫) (h4 : 0 < ⟪F.N 4, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0) (h6 : ⟪F.N 6, qU x⟫ < 0) (h7 : ⟪F.N 7, qU x⟫ < 0)
    (hz21 : ⟪x 2 - x 1, qU x⟫ < 0) (hz25 : ⟪x 2 - x 5, qU x⟫ < 0)
    (hz13 : ⟪x 1 - x 3, qU x⟫ < 0) (hz53 : ⟪x 5 - x 3, qU x⟫ < 0) : Gen.LexAny F :=
  lexAny_of_ra2_QP_g F hc hRA hdec hc3 hc4 h1 h2 h3 h4 h5 h6 h7 hz21 hz25 hz13 hz53

end Minimality.T24.OSpec
