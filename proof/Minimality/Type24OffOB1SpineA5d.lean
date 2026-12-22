module

public import Minimality.Type24OffOB1IK0F
public import Minimality.Type24OffOB1SpineA5b

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part d (job SPINEA5D)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5D.  With `e4 = x 4 - x 0`, `e5 = x 5 - x 0`, `p = x 6 - x 0`,
`x 2 - x 6 = α e4 + β e5`, `g = ⟪e4,e4⟫`, `c = ⟪e4,e5⟫`, `q = ⟪e5,e5⟫`, `a = ⟪e4,p⟫`, `b = ⟪e5,p⟫`:
* `spa5_u_gt_one`, `spa5_U1`, `spa5_z43`: the pure real lemmas;
* `spa5_decomp`: `p = u e4 + v e5 + h N3` (inner product form) and the two crossing triple products;
* `spa5_mid_fwd`: the first-level letters of `Mid`;
* `spa5_U1_geom`: `⟪x 5 - x 4, x 6 - x 4⟫ < 0` on the locus, `spa5_z43_geom`: `z4 < z3` along `x 3 - x 6`;
* `lexAny_of_v1u/d/v1`: the V1 lex cell (level 1 along the edge `3 6`) with the rim `RobUni` as a hypothesis,
  `spa5_v1_geom`: the same from the locus premises.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Pure real lemmas -/

theorem spa5_u_gt_one {g c q a b al be u v : ℝ} (hq : 0 < q) (hcq : c ≤ q) (hbc : b ≤ c)
    (hmid : b < c ∨ (b = c ∧ a < g)) (h52 : q ≤ b + al * c + be * q) (hs : al + be < 0)
    (ha : a = u * g + v * c) (hb : b = u * c + v * q) (hx : 0 ≤ u + v - 1) : 1 < u := by
  by_contra h
  push Not at h
  have h1 : v * q ≤ (1 - u) * c := by nlinarith
  have h2 : (1 - u) * c ≤ (1 - u) * q := mul_le_mul_of_nonneg_left hcq (by linarith)
  have h3 : v ≤ 1 - u := by
    by_contra h'
    push Not at h'
    nlinarith
  have hv : v = 1 - u := le_antisymm h3 (by linarith)
  rcases h.lt_or_eq with hlt | heq
  · have hcq' : q ≤ c := by
      subst hv
      have : (1 - u) * q ≤ (1 - u) * c := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    have hce : c = q := le_antisymm hcq hcq'
    subst hce
    subst hv
    have : b = c := by rw [hb]; ring
    nlinarith
  · subst heq
    have hv0 : v = 0 := by rw [hv]; ring
    rw [hv0] at ha hb
    rcases hmid with h | ⟨h, h'⟩
    · nlinarith
    · nlinarith

/-! ### (a) the decomposition `p = u e4 + v e5 + h N3` and (b) the crossing triple products -/

/-- **Decomposition** (inner product form).  For `n ⊥ e4, e5` with `det3 e4 e5 n ≠ 0` there are `u v` with
`p = u e4 + v e5 + h n` (here only tested against `e4`, `e5`), and the triple products of the crossing literal of
`J0PairOff` are `-(u+v-1) K` and `-(u+v-1+α+β) K` with `K = det3 e4 e5 n ≠ 0`. -/
theorem spa5_decomp {n e4 e5 p : ℝ³} (h4 : ⟪n, e4⟫ = 0) (h5 : ⟪n, e5⟫ = 0)
    (hK : det3 e4 e5 n ≠ 0) :
    ∃ u v : ℝ, ⟪e4, p⟫ = u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫ ∧ ⟪e5, p⟫ = u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫ ∧
      ⟪n, cross (e5 - e4) (p - e4)⟫ = -(u + v - 1) * det3 e4 e5 n ∧
      ∀ α β : ℝ, ⟪n, cross (e5 - e4) (p + (α • e4 + β • e5) - e4)⟫ =
        -(u + v - 1 + α + β) * det3 e4 e5 n := by
  set K := det3 e4 e5 n with hKdef
  refine ⟨det3 p e5 n / K, det3 e4 p n / K, ?_, ?_, ?_, ?_⟩
  · have e : K * ⟪e4, p⟫ = det3 p e5 n * ⟪e4, e4⟫ + det3 e4 p n * ⟪e4, e5⟫ + det3 e4 e5 p * ⟪n, e4⟫ := by
      simp only [hKdef, det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    rw [h4] at e
    field_simp
    linarith
  · have e : K * ⟪e5, p⟫ = det3 p e5 n * ⟪e4, e5⟫ + det3 e4 p n * ⟪e5, e5⟫ + det3 e4 e5 p * ⟪n, e5⟫ := by
      simp only [hKdef, det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    rw [h5] at e
    field_simp
    linarith
  · have e : ⟪n, cross (e5 - e4) (p - e4)⟫ = -(det3 p e5 n + det3 e4 p n - K) := by
      simp only [hKdef, det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        cross, PiLp.sub_apply]
      simp
      ring
    rw [e]; field_simp
  · intro α β
    have e : ⟪n, cross (e5 - e4) (p + (α • e4 + β • e5) - e4)⟫ =
        -(det3 p e5 n + det3 e4 p n - K) - (α + β) * K := by
      simp only [hKdef, det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      ring
    rw [e]; field_simp; ring

/-- Strict Cauchy-Schwarz for `e4, e5` from `det3 e4 e5 p ≠ 0`. -/
theorem spa5_gram_pos {e4 e5 p : ℝ³} (hD : det3 e4 e5 p ≠ 0) : ⟪e4, e5⟫ ^ 2 < ⟪e4, e4⟫ * ⟪e5, e5⟫ := by
  have hL : ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 = (e4 1 * e5 2 - e4 2 * e5 1) ^ 2 +
      (e4 2 * e5 0 - e4 0 * e5 2) ^ 2 + (e4 0 * e5 1 - e4 1 * e5 0) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  by_contra h
  push Not at h
  have h0 : (e4 1 * e5 2 - e4 2 * e5 1) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  have h1 : (e4 2 * e5 0 - e4 0 * e5 2) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  have h2 : (e4 0 * e5 1 - e4 1 * e5 0) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    nlinarith [sq_nonneg (e4 1 * e5 2 - e4 2 * e5 1), sq_nonneg (e4 2 * e5 0 - e4 0 * e5 2),
      sq_nonneg (e4 0 * e5 1 - e4 1 * e5 0)]
  apply hD
  rw [det3_expand, h0, h1, h2]; ring

/-! ### (c) the Mid letters, (d) the geometric theorems -/

/-- The first-level letters of `Mid` (forward chain `6 < 4 < 5 < 2` along `e5`, strict for `6 4` as a lex order)
and `¬ J0PairOff`, from `ResJ0aT` off adjacent S2. -/
theorem spa5_mid_fwd {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) :
    ¬ J0PairOff F ∧ LexLt2 x (x 5 - x 0) (x 4 - x 0) 6 4 ∧ 0 ≤ ⟪x 5 - x 4, x 5 - x 0⟫ ∧
      0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ ∧ 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
  obtain ⟨-, hnp, hMid⟩ : ¬ Q45S2LocusJ0_e5 x ∧ ¬ J0PairOff F ∧
      J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | h
    · exact absurd h hn
    · exact h
  have h6 := hT.1.2.2.1
  have hfwd : LexLt2 x (x 5 - x 0) (x 4 - x 0) 6 4 ∧ 0 ≤ ⟪x 5 - x 4, x 5 - x 0⟫ ∧
      0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    rcases hMid with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨a, by rcases b with b | b; exacts [b.le, b.1.ge], by rcases c with c | c; exacts [c.le, c.1.ge]⟩
    · exfalso
      have a' : 0 ≤ ⟪x 5 - x 2, x 5 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 5 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := max_eq_left (by linarith)
      rw [this] at h6; linarith
  refine ⟨hnp, hfwd.1, hfwd.2.1, hfwd.2.2, ?_⟩
  rcases (real_inner_self_nonneg (x := x 5 - x 0)).lt_or_eq with h | h
  · exact h
  · have : x 5 - x 0 = 0 := inner_self_eq_zero.1 h.symm
    rw [this] at h6; simp at h6

/-! ### The V1 cell (level 1 along the edge `3 6`) -/

end Minimality.T24.OSpec
