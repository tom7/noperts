module

public import Minimality.Type24OffOB1SpineA5h

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part i (job SPINEA5M)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5M item 3.  The branch where V1 fails (`¬ L`), without `sepA`:
the view V3a is a lex cell (rim `3 4 6 2` for `t > 1`, `2 5 3 4 6` for `t < 1`).
* pure lemmas `spa5m_cross` (segments `[4,5]` and `[6,2]` meet), `spa5m_F235`, `spa5m_F235_comb`, `spa5m_N7`,
  the 5-cycle clause table `spa5m_five`, `spa5m_robUni4/5`;
* `spa5_v3a_notL_geom`: `Gen.LexAny F` on that branch.  Hypotheses not yet derived: `t ≠ 1`, the strict not-L atom,
  not-sepA in plane letters, `126` up along `x0 - x4`, and (for `t < 1`) the crossing of `[6,2]` and `[4,5]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Crossing lemma (pure real): the segments [4,5] and [6,2] of the plane meet. -/
theorem spa5m_cross {E2 E6 g c lam mu : ℝ} (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hK : E6 + lam * (E2 - E6) = (1 - mu) * g + mu * c) (hM : max g c < E2) : E6 ≤ max g c := by
  have h1 : (1 - mu) * g + mu * c ≤ max g c := by
    have a : g ≤ max g c := le_max_left _ _
    have b : c ≤ max g c := le_max_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 a), mul_nonneg hm (sub_nonneg.2 b)]
  have hpos : 0 < E2 - E6 := by
    by_contra h
    push Not at h
    have : lam * (E2 - E6) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl h
    nlinarith
  nlinarith [mul_nonneg hl hpos.le]

/-- F235 (pure real): `n4 = ⟪N,e4⟫`, `n5 = ⟪N,e5⟫ > 0`, `s n4 + (t-1) n5 = 0`, `⟪N, x2-x6⟫ = α n4 + β n5 > 0`. -/
theorem spa5m_F235 {s t α β n4 n5 : ℝ} (hs : 0 < s) (h5 : 0 < n5) (hr : s * n4 + (t - 1) * n5 = 0)
    (hf : 0 < α * n4 + β * n5) : -α * (1 - t) < β * s := by
  have h1 : s * (α * n4 + β * n5) = (α * (1 - t) + β * s) * n5 := by linear_combination α * hr
  have : 0 < (α * (1 - t) + β * s) * n5 := by rw [← h1]; exact mul_pos hs hf
  have := pos_of_mul_pos_left this h5.le
  linarith

/-- Consequence of F235 for the plane letters (`E2 - E6 = be c - A g`, `E3 - E5 = s g - (1-t) c`):
`(1-t)(E2-E6) + be (E3-E5) = g (be s - A (1-t)) ≥ 0`. -/
theorem spa5m_F235_comb {s t A be g c : ℝ} (hg : 0 ≤ g) (hF : A * (1 - t) < be * s) :
    0 ≤ (1 - t) * (be * c - A * g) + be * (s * g - (1 - t) * c) := by
  nlinarith [mul_nonneg hg (sub_nonneg.2 hF.le)]

/-- Geometric F235 along `hdec`, `hd`. -/
theorem spa5m_F235_geom (F : S0xFac 9 s0x_S24 x) {s t α β : ℝ} (hs : 0 < s)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : -α * (1 - t) < β * s := by
  have n5 : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
  have p5 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [n5]; linarith [F.neg 6 0 (by decide)]
  have r3 := congrArg (fun w => ⟪F.N 6, w⟫) hdec
  have r2 := congrArg (fun w => ⟪F.N 6, w⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at r3 r2
  have e3 : ⟪F.N 6, x 3 - x 0⟫ = -F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 3 (by decide)]; ring
  have e2 : ⟪F.N 6, x 2 - x 6⟫ = -F.f 6 (x 6) := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; ring
  have h6 := F.neg 6 6 (by decide)
  exact spa5m_F235 (n4 := ⟪F.N 6, x 4 - x 0⟫) (n5 := ⟪F.N 6, x 5 - x 0⟫) hs p5
    (by linarith) (by linarith)


/-- Not weakly separated (the clause pair of a 4-cycle diagonal pair, as in `spa5_v3a4`). -/
def spa5mNS (a b c d : ℝ) : Prop := (c < a ∨ c < b ∨ d < a ∨ d < b) ∧ (a < c ∨ a < d ∨ b < c ∨ b < d)

set_option maxHeartbeats 4000000 in
/-- The five diagonal-separation conditions of the 5-cycle `2 5 3 4 6` (V3a, `t < 1`) in plane letters
`E4 = g`, `E5 = c`, `E3`, `E6`, `E2`. -/
theorem spa5m_five {g c s t A be lam mu E2 E3 E6 : ℝ} (hg : 0 < g) (ht : 0 < t)
    (ht1 : t < 1) (hbe : 1 ≤ be)
    (h3 : E3 = s * g + t * c) (h2 : E2 = E6 + be * c - A * g)
    (hF : A * (1 - t) < be * s) (hL : E3 < E6)
    (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hK : E6 + lam * (E2 - E6) = (1 - mu) * g + mu * c)
    (hS : spa5mNS E3 E6 g E2) :
    spa5mNS E2 E3 c g ∧ spa5mNS E2 E3 c E6 ∧ spa5mNS E2 g c E6 ∧ spa5mNS E2 g E3 E6 ∧ spa5mNS c g E3 E6 := by
  have hX := spa5m_cross hl hl1 hm hm1 hK
  have hFc : 0 < (1 - t) * (E2 - E6) + be * (E3 - c) := by
    rw [h2, h3]; nlinarith [mul_pos hg (sub_pos.2 hF)]
  have hX2 : E2 ≤ g ∨ E2 ≤ c ∨ E6 ≤ g ∨ E6 ≤ c := by
    by_cases h : max g c < E2
    · have := hX h
      rcases le_max_iff.1 this with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases le_max_iff.1 (not_lt.1 h) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hF' : E6 < E2 ∨ c < E3 := by
    by_contra h
    push Not at h
    nlinarith [h.1, h.2]
  unfold spa5mNS at *
  obtain ⟨hS1, hS2⟩ := hS
  refine ⟨?_, ?_, ?_, ⟨by tauto, by tauto⟩, ?_⟩ <;> refine ⟨?_, ?_⟩ <;> by_contra hh <;>
    simp only [not_or, not_lt] at hh <;> obtain ⟨hh1, hh2, hh3, hh4⟩ := hh <;> exfalso <;>
    rcases hF' with h | h <;> rcases hX2 with k | k | k | k <;> rcases hS1 with m | m | m | m <;>
    rcases hS2 with n | n | n | n <;> linarith


/-! ### Rim lemmas -/

theorem spa5mNS_aff {a b c d K : ℝ} (h : spa5mNS a b c d) : spa5mNS (K - a) (K - b) (K - c) (K - d) := by
  unfold spa5mNS at *
  simp only [sub_lt_sub_iff_left]
  tauto

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedSimpArgs false in
/-- 4-cycle `RobUni` from the two diagonal clauses. -/
theorem spa5m_robUni4 {z : ZMod 4 → ℝ} (h : spa5mNS (z 0) (z 2) (z 1) (z 3)) : RobUni z := by
  obtain ⟨h1, h2⟩ := h
  intro B b c d hb hbc hcd hd
  have hB : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rintro ⟨e1, e2, e3, e4⟩
  interval_cases d <;> interval_cases c <;> interval_cases b <;> rcases hB B with rfl | rfl | rfl | rfl <;>
    simp [(show (((0:ZMod 4)) + 1 = 1) from by decide), (show (((0:ZMod 4)) + 2 = 2) from by decide), (show (((0:ZMod 4)) + 3 = 3) from by decide), (show (((1:ZMod 4)) + 1 = 2) from by decide), (show (((1:ZMod 4)) + 2 = 3) from by decide), (show (((1:ZMod 4)) + 3 = 0) from by decide), (show (((2:ZMod 4)) + 1 = 3) from by decide), (show (((2:ZMod 4)) + 2 = 0) from by decide), (show (((2:ZMod 4)) + 3 = 1) from by decide), (show (((3:ZMod 4)) + 1 = 0) from by decide), (show (((3:ZMod 4)) + 2 = 1) from by decide), (show (((3:ZMod 4)) + 3 = 2) from by decide)] at e1 e2 e3 e4 <;>
    first | (rcases h1 with k | k | k | k <;> linarith) | (rcases h2 with k | k | k | k <;> linarith)

set_option maxHeartbeats 1000000 in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedSimpArgs false in
/-- 5-cycle `RobUni` from the five diagonal clauses (rim positions `0 .. 4`). -/
theorem spa5m_robUni5 {z : ZMod 5 → ℝ} (n1 : spa5mNS (z 0) (z 2) (z 1) (z 3))
    (n2 : spa5mNS (z 0) (z 2) (z 1) (z 4)) (n3 : spa5mNS (z 0) (z 3) (z 1) (z 4))
    (n4 : spa5mNS (z 0) (z 3) (z 2) (z 4)) (n5 : spa5mNS (z 1) (z 3) (z 2) (z 4)) : RobUni z := by
  intro B b c d hb hbc hcd hd
  have hB : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rintro ⟨e1, e2, e3, e4⟩
  interval_cases d <;> interval_cases c <;> interval_cases b <;> rcases hB B with rfl | rfl | rfl | rfl | rfl <;>
    simp [(show (((0:ZMod 5)) + 1 = 1) from by decide), (show (((0:ZMod 5)) + 2 = 2) from by decide), (show (((0:ZMod 5)) + 3 = 3) from by decide), (show (((0:ZMod 5)) + 4 = 4) from by decide), (show (((1:ZMod 5)) + 1 = 2) from by decide), (show (((1:ZMod 5)) + 2 = 3) from by decide), (show (((1:ZMod 5)) + 3 = 4) from by decide), (show (((1:ZMod 5)) + 4 = 0) from by decide), (show (((2:ZMod 5)) + 1 = 3) from by decide), (show (((2:ZMod 5)) + 2 = 4) from by decide), (show (((2:ZMod 5)) + 3 = 0) from by decide), (show (((2:ZMod 5)) + 4 = 1) from by decide), (show (((3:ZMod 5)) + 1 = 4) from by decide), (show (((3:ZMod 5)) + 2 = 0) from by decide), (show (((3:ZMod 5)) + 3 = 1) from by decide), (show (((3:ZMod 5)) + 4 = 2) from by decide), (show (((4:ZMod 5)) + 1 = 0) from by decide), (show (((4:ZMod 5)) + 2 = 1) from by decide), (show (((4:ZMod 5)) + 3 = 2) from by decide), (show (((4:ZMod 5)) + 4 = 3) from by decide)] at e1 e2 e3 e4 <;>
    first
    | (rcases n1.1 with k | k | k | k <;> linarith) | (rcases n1.2 with k | k | k | k <;> linarith)
    | (rcases n2.1 with k | k | k | k <;> linarith) | (rcases n2.2 with k | k | k | k <;> linarith)
    | (rcases n3.1 with k | k | k | k <;> linarith) | (rcases n3.2 with k | k | k | k <;> linarith)
    | (rcases n4.1 with k | k | k | k <;> linarith) | (rcases n4.2 with k | k | k | k <;> linarith)
    | (rcases n5.1 with k | k | k | k <;> linarith) | (rcases n5.2 with k | k | k | k <;> linarith)

/-- 236 is down along `x0 - x4` (pure real). -/
theorem spa5m_N7 {s t α β n4 n5 κ : ℝ} (hs : 0 < s) (ht : 0 < t) (hα : α < 0) (hβ : 0 < β) (hκ : 0 < κ)
    (h1 : s * n4 + t * n5 = κ) (h2 : α * n4 + β * n5 = 0) : 0 < n4 := by
  have key : (β * s - t * α) * n4 = β * κ := by linear_combination β * h1 - t * h2
  have hp : 0 < β * s - t * α := by nlinarith [mul_pos hβ hs, mul_pos ht (neg_pos.2 hα)]
  by_contra h
  push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h, mul_pos hβ hκ]


/-! ### The V3a cell on the not-L, not-sepA part -/

open Minimality.LexCell Minimality.T24.ViewGen

/-- V3a = (x0 - x4, x0 - x1, x0 - x2). -/
def levV3a : Fin 3 → Lev := ![.pair 0 4, .pair 0 1, .pair 0 2]
def rimV3a : ZMod 4 → Fin 7 := ![3, 4, 6, 2]
def rimV3b : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def UV3a : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
def DnV3a : Finset (Fin 9) := {7, 8}
def UV3b : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def DnV3b : Finset (Fin 9) := {6, 7, 8}

/-- `K - E` form of the level-1 depth. -/
theorem spa5m_z (x : Fin 7 → ℝ³) (v : Fin 7) :
    ⟪x v, x 0 - x 4⟫ = ⟪x 0, x 0 - x 4⟫ - ⟪x 4 - x 0, x v - x 0⟫ := by
  have e : x 0 - x 4 = -(x 4 - x 0) := by abel
  have h : ⟪x v, x 0 - x 4⟫ = ⟪x v - x 0, x 0 - x 4⟫ + ⟪x 0, x 0 - x 4⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [h]
  conv_lhs => rw [show x 0 - x 4 = -(x 4 - x 0) from e, inner_neg_right, real_inner_comm (x 4 - x 0) (x v - x 0)]
  rw [show x 0 - x 4 = -(x 4 - x 0) from e]
  ring


theorem spa5m_rimV3a_cyc : S0xCycUD s0x_S24 rimV3a UV3a DnV3a := by decide
theorem spa5m_rimV3b_cyc : S0xCycUD s0x_S24 rimV3b UV3b DnV3b := by decide

/-- Facet letters of the V3a view from the locus data (`x 3 - x 0 = s e4 + t e5`, `x 2 - x 6 = α e4 + β e5`). -/
theorem spa5m_facets (F : S0xFac 9 s0x_S24 x) {s t α β : ℝ} (ht : 0 < t) (hα : α < 0) (hβ : 0 < β)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < s ∧ 0 < ⟪F.N 3, x 0 - x 1⟫ ∧ 0 < ⟪F.N 4, x 0 - x 1⟫ ∧ ⟪F.N 7, x 0 - x 4⟫ < 0 ∧
      s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ ∧ 0 < ⟪F.N 6, x 5 - x 0⟫ ∧
      ⟪F.N 6, x 0 - x 4⟫ = -⟪F.N 6, x 4 - x 0⟫ := by
  have hs : 0 < s := by
    have r := congrArg (fun w => ⟪F.N 2, w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at r
    rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at r
    have := F.neg 2 3 (by decide)
    have := F.neg 2 4 (by decide)
    nlinarith
  have i34 : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
  have i44 : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by rw [F.inner_sub, F.zero 4 0 (by decide)]; ring
  have n5 : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
  have p5 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by rw [n5]; linarith [F.neg 6 0 (by decide)]
  have r3 := congrArg (fun w => ⟪F.N 6, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at r3
  have e3 : ⟪F.N 6, x 3 - x 0⟫ = -F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 3 (by decide)]; ring
  have e35 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e35' : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  have r35 : ⟪F.N 6, x 3 - x 5⟫ = ⟪F.N 6, x 3 - x 0⟫ - ⟪F.N 6, x 5 - x 0⟫ := by
    rw [e35', inner_sub_right]
  have hr : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ := by linarith
  have n7 : ⟪F.N 7, x 0 - x 4⟫ < 0 := by
    have r3' := congrArg (fun w => ⟪F.N 7, w⟫) hdec
    have r2' := congrArg (fun w => ⟪F.N 7, w⟫) hd
    simp only [inner_add_right, real_inner_smul_right] at r3' r2'
    have e3' : ⟪F.N 7, x 3 - x 0⟫ = -F.f 7 (x 0) := by
      rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
    have e2' : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
      rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
    have := spa5m_N7 hs ht hα hβ (n4 := ⟪F.N 7, x 4 - x 0⟫) (n5 := ⟪F.N 7, x 5 - x 0⟫)
      (κ := -F.f 7 (x 0)) (by linarith [F.neg 7 0 (by decide)]) (by linarith) (by linarith)
    have e : ⟪F.N 7, x 0 - x 4⟫ = -⟪F.N 7, x 4 - x 0⟫ := by
      rw [← inner_neg_right]; congr 1; abel
    linarith
  refine ⟨hs, by rw [i34]; linarith [F.neg 3 1 (by decide)], by rw [i44]; linarith [F.neg 4 1 (by decide)],
    n7, hr, p5, ?_⟩
  rw [← inner_neg_right]; congr 1; abel


set_option maxHeartbeats 1000000 in
/-- **V3a on the not-L, not-sepA part** (`spa5_v1_up_geom''` without `hL`; `d = x3 - x6`).  Extra hypotheses
(see LEAN-REPORT SPINEA5M): `hL4` (strict not-L atom `z4 < z0`), `hS` (not weakly sepA in the plane letters
`E v = ⟪x4 - x0, x v - x0⟫`), `h126` (126 up along `x0 - x4`, i.e. `a4 > 1`), `ht1 : t ≠ 1`, and for `t < 1` the
crossing `hX` (segments `[4,5]` and `[6,2]` meet). -/
theorem spa5_v3a_notL_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (ht1 : t ≠ 1)
    (h126 : 0 < ⟪F.N 5, x 0 - x 4⟫)
    (hL4 : ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫)
    (hS : ¬ (max ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫ ≤ min ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ ∨
      max ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ min ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫))
    (hX : t < 1 → ∃ lam mu : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧
      x 6 + lam • (x 2 - x 6) = (1 - mu) • x 4 + mu • x 5) :
    Gen.LexAny F := by
  have hab := spa5_beta_ge_one' hT hn hNT hd
  obtain ⟨u, v, -, ha, -⟩ := spa5_u_geom hT hn hd
  obtain ⟨hs, f3, f4, f7, hr, p5, e6⟩ := spa5m_facets F ht (by linarith [hab.1]) (by linarith [hab.2]) hd hdec
  have T := type24OfFac F
  have hne : x 4 - x 0 ≠ 0 := sub_ne_zero.2 (fun h => absurd (T.inj h) (by decide))
  have hg : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 hne
  have c1 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := rfl
  have E3 : ⟪x 4 - x 0, x 3 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have E2 : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 4 - x 0, x 6 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ -
      (-α) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have : x 2 - x 0 = (α • (x 4 - x 0) + β • (x 5 - x 0)) + (x 6 - x 0) := by rw [← hd]; abel
    rw [this, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hLE : ⟪x 4 - x 0, x 3 - x 0⟫ < ⟪x 4 - x 0, x 6 - x 0⟫ := by
    have : ⟪x 4 - x 0, x 3 - x 6⟫ = ⟪x 4 - x 0, x 3 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have h2 : ⟪x 4 - x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ := inner_sub_left _ _ _
    linarith
  have hS' := spa5_v3a4 hS
  have hNS : spa5mNS ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫ ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ :=
    ⟨hS'.2, hS'.1⟩
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · -- t < 1: 5-cycle 2 5 3 4 6
    obtain ⟨lam, mu, hl, hl1, hm, hm1, hK⟩ := hX hlt
    have hK' : ⟪x 4 - x 0, x 6 - x 0⟫ + lam * (⟪x 4 - x 0, x 2 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫) =
        (1 - mu) * ⟪x 4 - x 0, x 4 - x 0⟫ + mu * ⟪x 4 - x 0, x 5 - x 0⟫ := by
      have := congrArg (fun w => ⟪x 4 - x 0, w - x 0⟫) hK
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, sub_smul, one_smul] at this
      simp only [inner_sub_right] at this ⊢
      nlinarith [this]
    have hF := spa5m_F235_geom F hs hd hdec
    obtain ⟨n1, n2, n3, n4, n5⟩ := spa5m_five (g := ⟪x 4 - x 0, x 4 - x 0⟫) (c := ⟪x 4 - x 0, x 5 - x 0⟫)
      hg ht hlt hab.2 E3 E2 hF hLE hl hl1 hm hm1 hK' hNS
    have hz := spa5m_robUni5 (z := fun i : ZMod 5 => ⟪x (rimV3b i), x 0 - x 4⟫) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 3, spa5m_z x 5, spa5m_z x 4]; exact spa5mNS_aff n1) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 3, spa5m_z x 5, spa5m_z x 6]; exact spa5mNS_aff n2) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 4, spa5m_z x 5, spa5m_z x 6]; exact spa5mNS_aff n3) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 4, spa5m_z x 3, spa5m_z x 6]; exact spa5mNS_aff n4) (by
      show spa5mNS ⟪x 5, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 5, spa5m_z x 4, spa5m_z x 3, spa5m_z x 6]; exact spa5mNS_aff n5)
    have f6 : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
      rw [e6]
      have h1 : 0 < s * ⟪F.N 6, x 4 - x 0⟫ := by rw [hr]; exact mul_pos (by linarith) p5
      have := (mul_pos_iff_of_pos_left hs).1 h1
      linarith
    exact lexAny_of_view_R F levV3a (fun _ => 0) rimV3b UV3b DnV3b
      [(3, 1, .pos), (4, 1, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg)] ⟨f3, f4, h126, f6, f7⟩ []
      trivial (by decide) (robUniLex_of_robUni_fst hz)
  · -- t > 1: 4-cycle 3 4 6 2
    have f6 : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
      rw [e6]
      have h1 : s * ⟪F.N 6, x 4 - x 0⟫ < 0 := by rw [hr]; nlinarith
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hs.le (show 0 ≤ ⟪F.N 6, x 4 - x 0⟫ by linarith)]
    have hz := spa5m_robUni4 (z := fun i : ZMod 4 => ⟪x (rimV3a i), x 0 - x 4⟫) (by
      show spa5mNS ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 2, x 0 - x 4⟫
      rw [spa5m_z x 3, spa5m_z x 6, spa5m_z x 4, spa5m_z x 2]; exact spa5mNS_aff hNS)
    exact lexAny_of_view_R F levV3a (fun _ => 0) rimV3a UV3a DnV3a
      [(3, 1, .pos), (4, 1, .pos), (5, 0, .pos), (6, 0, .pos), (7, 0, .neg)] ⟨f3, f4, h126, f6, f7⟩ []
      trivial (by decide) (robUniLex_of_robUni_fst hz)


/-! ### Satisfiable instances of the pure lemmas -/

example : (0 : ℝ) ≤ 1 := by
  have := spa5m_cross (E2 := 2) (E6 := 0) (g := 1) (c := 1) (lam := 1 / 2) (mu := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢

example : -(-1 : ℝ) * (1 - 0) < 2 * 1 :=
  spa5m_F235 (s := 1) (t := 0) (n4 := 1) (n5 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (0 : ℝ) < 1 :=
  spa5m_N7 (s := 1) (t := 1) (α := -1) (β := 1) (n4 := 1) (n5 := 1) (κ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : True := by
  have := spa5m_five (g := 1 / 4) (c := 0) (s := 3 / 4) (t := 5 / 8) (A := 3 / 2) (be := 11 / 4) (lam := 1)
    (mu := 1 / 2) (E2 := 1 / 8) (E3 := 3 / 16) (E6 := 1 / 2) (hg := by norm_num) (ht := by norm_num)
    (ht1 := by norm_num) (hbe := by norm_num) (h3 := by norm_num) (h2 := by norm_num) (hF := by norm_num)
    (hL := by norm_num) (hl := by norm_num) (hl1 := by norm_num) (hm := by norm_num) (hm1 := by norm_num)
    (hK := by norm_num) (hS := by norm_num [spa5mNS])
  trivial

end Minimality.T24.OSpec
