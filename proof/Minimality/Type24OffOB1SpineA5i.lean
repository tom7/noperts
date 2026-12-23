module

public import MathlibSubset
public import Minimality.Type24ViewGen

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
private theorem spa5m_cross {E2 E6 g c lam mu : ℝ} (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hK : E6 + lam * (E2 - E6) = (1 - mu) * g + mu * c) (hM : max g c < E2) : E6 ≤ max g c := by
  have h1 : (1 - mu) * g + mu * c ≤ max g c := by
    have a : g ≤ max g c := le_max_left _ _
    have b : c ≤ max g c := le_max_right _ _
    nlinarith only [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 a), mul_nonneg hm (sub_nonneg.2 b)]
  have hpos : 0 < E2 - E6 := by
    by_contra h
    push Not at h
    have : lam * (E2 - E6) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl h
    nlinarith
  nlinarith only [h1, hK, mul_nonneg hl hpos.le]

/-- F235 (pure real): `n4 = ⟪N,e4⟫`, `n5 = ⟪N,e5⟫ > 0`, `s n4 + (t-1) n5 = 0`, `⟪N, x2-x6⟫ = α n4 + β n5 > 0`. -/
private theorem spa5m_F235 {s t α β n4 n5 : ℝ} (hs : 0 < s) (h5 : 0 < n5) (hr : s * n4 + (t - 1) * n5 = 0)
    (hf : 0 < α * n4 + β * n5) : -α * (1 - t) < β * s := by
  have h1 : s * (α * n4 + β * n5) = (α * (1 - t) + β * s) * n5 := by linear_combination α * hr
  have : 0 < (α * (1 - t) + β * s) * n5 := by rw [← h1]; exact mul_pos hs hf
  have := pos_of_mul_pos_left this h5.le
  linarith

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
private theorem spa5m_five {g c s t A be lam mu E2 E3 E6 : ℝ} (hg : 0 < g) (ht : 0 < t)
    (ht1 : t < 1) (hbe : 1 ≤ be)
    (h3 : E3 = s * g + t * c) (h2 : E2 = E6 + be * c - A * g)
    (hF : A * (1 - t) < be * s) (hL : E3 < E6)
    (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hK : E6 + lam * (E2 - E6) = (1 - mu) * g + mu * c)
    (hS : spa5mNS E3 E6 g E2) :
    spa5mNS E2 E3 c g ∧ spa5mNS E2 E3 c E6 ∧ spa5mNS E2 g c E6 ∧ spa5mNS E2 g E3 E6 ∧ spa5mNS c g E3 E6 := by
  have hX := spa5m_cross hl hl1 hm hm1 hK
  have hFc : 0 < (1 - t) * (E2 - E6) + be * (E3 - c) := by
    rw [h2, h3]; nlinarith only [mul_pos hg (sub_pos.2 hF)]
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
    nlinarith only [h2, h3, hF, hbe, hg, ht1, h.1, h.2]
  unfold spa5mNS at *
  obtain ⟨hS1, hS2⟩ := hS
  refine ⟨?_, ?_, ?_, ⟨by rcases hS2 with n | n | n | n <;> simp only [n, true_or, or_true], by
    rcases hS1 with m | m | m | m <;> simp only [m, true_or, or_true]⟩, ?_⟩ <;> refine ⟨?_, ?_⟩ <;> by_contra hh <;>
    simp only [not_or, not_lt] at hh <;> obtain ⟨hh1, hh2, hh3, hh4⟩ := hh <;> exfalso <;>
    rcases hF' with h | h <;> rcases hX2 with k | k | k | k <;> rcases hS1 with m | m | m | m <;>
    rcases hS2 with n | n | n | n <;> linarith

/-! ### Rim lemmas -/

/-- 236 is down along `x0 - x4` (pure real). -/
private theorem spa5m_N7 {s t α β n4 n5 κ : ℝ} (hs : 0 < s) (ht : 0 < t) (hα : α < 0) (hβ : 0 < β) (hκ : 0 < κ)
    (h1 : s * n4 + t * n5 = κ) (h2 : α * n4 + β * n5 = 0) : 0 < n4 := by
  have key : (β * s - t * α) * n4 = β * κ := by linear_combination β * h1 - t * h2
  have hp : 0 < β * s - t * α := by nlinarith only [mul_pos hβ hs, mul_pos ht (neg_pos.2 hα)]
  by_contra h
  push Not at h
  nlinarith only [key, mul_nonpos_of_nonneg_of_nonpos hp.le h, mul_pos hβ hκ]

/-! ### The V3a cell on the not-L, not-sepA part -/

open Minimality.LexCell Minimality.T24.ViewGen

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
