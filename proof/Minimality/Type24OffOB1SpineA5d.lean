module

public import Minimality.Type24OffOB1IK0F
public import Minimality.Type24OffOB1SpineA5b
public import Minimality.Type24OffOB1SpineA5c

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

theorem spa5_U1 {g c q a b al be u v : ℝ} (hq : 0 < q) (hG : c ^ 2 < g * q) (hcq : c ≤ q) (hbc : b ≤ c)
    (hmid : b < c ∨ (b = c ∧ a < g)) (h52 : q ≤ b + al * c + be * q) (hs : al + be < 0)
    (ha : a = u * g + v * c) (hb : b = u * c + v * q) (hx : 0 ≤ u + v - 1) : b - a + g - c < 0 := by
  have hu := spa5_u_gt_one hq hcq hbc hmid h52 hs ha hb hx
  have key : q * (b - a + g - c) < (q - c) * (b - c) := by
    have e : b - a + g - c = (u - 1) * (c - g) + v * (q - c) := by rw [ha, hb]; ring
    rw [e]
    have := mul_pos (sub_pos.2 hu) (sub_pos.2 hG)
    nlinarith [hb]
  have : (q - c) * (b - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hq.le hn]

/-- D2: `z4 < z3` along `x 3 - x 6`.  `A = g - a = ⟪e4, x4 - x6⟫`, `B = c - b = ⟪e5, x4 - x6⟫`,
`m = x3 - x4 = (s-1) e4 + t e5`. -/
theorem spa5_z43 {s t g c a b : ℝ} (hs : s ≤ 1) (hst : 1 < s + t) (ht : 0 < t)
    (hmid : b < c ∨ (b = c ∧ a < g)) (hU1 : b - a + g - c < 0) :
    0 < (s - 1) * (g - a) + t * (c - b) := by
  have hB : 0 < c - b := by
    rcases hmid with h | ⟨h, h'⟩
    · linarith
    · exfalso; rw [h] at hU1; linarith
  by_cases hA : g - a ≤ 0
  · nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 hA), mul_pos ht hB]
  · push Not at hA
    nlinarith [mul_pos (sub_pos.2 hst) hA, mul_pos ht (show 0 < c - b - (g - a) by linarith)]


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

/-- `U1` for vectors: `n ⊥ e4, e5`, `Mid` letters of the first level along `e5`, `α + β < 0` and the failure of
the first crossing literal of `J0PairOff` give `⟪e5 - e4, p - e4⟫ < 0`. -/
theorem spa5_U1_vec {n e4 e5 p : ℝ³} {α β : ℝ} (h4 : ⟪n, e4⟫ = 0) (h5 : ⟪n, e5⟫ = 0)
    (hD : det3 e4 e5 p ≠ 0) (hnp : ⟪n, p⟫ ≠ 0) (hq : 0 < ⟪e5, e5⟫)
    (hmid : 0 < ⟪e4 - p, e5⟫ ∨ (⟪e4 - p, e5⟫ = 0 ∧ 0 < ⟪e4 - p, e4⟫))
    (hcq : 0 ≤ ⟪e5 - e4, e5⟫) (h52 : 0 ≤ ⟪p + (α • e4 + β • e5) - e5, e5⟫) (hs : α + β < 0)
    (hpair : ¬ 0 < ⟪n, cross (e5 - e4) (p - e4)⟫ * ⟪n, cross (e5 - e4) (p + (α • e4 + β • e5) - e4)⟫) :
    ⟪e5 - e4, p - e4⟫ < 0 := by
  have hK : det3 e4 e5 n ≠ 0 := by
    intro h0
    have e := Minimality.T24.Cell.det3_mul_inner_of_perp n e4 e5 n p h4 h5
    simp only [spa5_split_det3] at e
    rw [h0, zero_mul] at e
    have hnn : ⟪n, n⟫ = 0 := by
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h hD
      · exact h
    exact hnp (by rw [inner_self_eq_zero.1 hnn]; simp)
  obtain ⟨u, v, ha, hb, hA1, hA2⟩ := spa5_decomp (p := p) h4 h5 hK
  have hA2 := hA2 α β
  have hKK : 0 < det3 e4 e5 n * det3 e4 e5 n := mul_self_pos.2 hK
  rw [hA1, hA2] at hpair
  have hx : 0 ≤ u + v - 1 := by
    by_contra hneg
    push Not at hneg
    apply hpair
    have : 0 < (u + v - 1) * (u + v - 1 + α + β) := by nlinarith
    nlinarith [mul_pos this hKK]
  have c1 : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  have c2 : ⟪p, e5⟫ = ⟪e5, p⟫ := real_inner_comm _ _
  have c3 : ⟪p, e4⟫ = ⟪e4, p⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left, c1, c2, c3] at hmid hcq h52 ⊢
  have key := spa5_U1 (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫) (a := ⟪e4, p⟫) (b := ⟪e5, p⟫)
    (al := α) (be := β) (u := u) (v := v) hq (spa5_gram_pos hD) (by linarith) (by
      rcases hmid with h | ⟨h, -⟩ <;> linarith)
    (by
      rcases hmid with h | ⟨h, h'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩)
    (by linarith) hs ha hb hx
  linarith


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

/-- **`spa5_U1_geom`**: on `ResJ0aT` off adjacent S2 (so `¬ J0PairOff`) with `x 2 - x 6 = α e4 + β e5`:
`⟪x 5 - x 4, x 6 - x 4⟫ < 0`.  (`¬ J0TiltOK` is not needed.) -/
theorem spa5_U1_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : ⟪x 5 - x 4, x 6 - x 4⟫ < 0 := by
  obtain ⟨hPO, hm, h45, h25, hq⟩ := spa5_mid_fwd hT hn
  have hs := spa5_sum_neg F hd hT.1.1
  have hpos := spa5_Om_D_pos F
  have h4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hr : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hnp : ⟪F.N 3, x 6 - x 0⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have e46 : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
  have e54 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have e64 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  have e24 : x 2 - x 4 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) - (x 4 - x 0) := by
    rw [← hd]; abel
  have e25 : x 2 - x 5 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) - (x 5 - x 0) := by
    rw [← hd]; abel
  have hm' : 0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ ∨ (⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ = 0 ∧
      0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 4 - x 0⟫) := by
    rw [← e46]; exact hm
  rw [e54, e64]
  refine spa5_U1_vec h4 h5 hD hnp hq hm' (by rw [← e54]; exact h45) (by rw [← e25]; exact h25) hs ?_
  intro hlt
  apply hPO
  left
  rw [e54, e64, e24]
  exact hlt

/-- `z4 < z3` for vectors: `m = (s-1) e4 + t e5`, `0 < ⟪m, m + (e4 - p)⟫`. -/
theorem spa5_z43_vec {e4 e5 p : ℝ³} {s t : ℝ} (hs : s ≤ 1) (hst : 1 < s + t) (ht : 0 < t)
    (hm : 0 < ⟪e4 - p, e5⟫ ∨ (⟪e4 - p, e5⟫ = 0 ∧ 0 < ⟪e4 - p, e4⟫)) (hU : ⟪e5 - e4, p - e4⟫ < 0) :
    0 < ⟪(s - 1) • e4 + t • e5, (s - 1) • e4 + t • e5 + (e4 - p)⟫ := by
  have c1 : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  have c2 : ⟪p, e5⟫ = ⟪e5, p⟫ := real_inner_comm _ _
  have c3 : ⟪p, e4⟫ = ⟪e4, p⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, c1, c2, c3] at hU hm
  have hz := spa5_z43 (s := s) (t := t) (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (a := ⟪e4, p⟫) (b := ⟪e5, p⟫)
    hs hst ht
    (by
      rcases hm with h | ⟨h, h'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩) (by linarith)
  have hsq := real_inner_self_nonneg (x := (s - 1) • e4 + t • e5)
  have : 0 < ⟪(s - 1) • e4 + t • e5, e4 - p⟫ := by
    simp only [inner_add_left, real_inner_smul_left, inner_sub_right, c1]
    linarith
  rw [inner_add_right]; linarith

/-- `z4 < z3` along `x 3 - x 6` (`x 3 - x 0 = s e4 + t e5`, `0 < t`, `1 < s + t`; `s ≤ 1` is in `ResJ0a`). -/
theorem spa5_z43_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 4, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
  obtain ⟨-, hm, -⟩ := spa5_mid_fwd hT hn
  have hU := spa5_U1_geom hT hn hd
  have e46 : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
  have hm' : 0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ ∨ (⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ = 0 ∧
      0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 4 - x 0⟫) := by
    rw [← e46]; exact hm
  have e54 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have e64 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  rw [e54, e64] at hU
  have hz := spa5_z43_vec hT.1.2.1 hst ht hm' hU
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec]; module
  have e36 : x 3 - x 6 = (x 3 - x 4) + ((x 4 - x 0) - (x 6 - x 0)) := by abel
  rw [← e34, ← e36] at hz
  rw [← sub_pos, ← inner_sub_left]
  exact hz


/-! ### The V1 cell (level 1 along the edge `3 6`) -/

/-- V1 = (x3 - x6, x0 - x3, x0 - x1): level 1 along the polytope edge `3 6`. -/
def levV1 : Fin 3 → Lev := ![.pair 3 6, .pair 0 3, .pair 0 1]
/-- 012 up: rim 0 1 2 3 4, up facets 012 025 0345 235. -/
def rimV1u : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UV1u : Finset (Fin 9) := {0, 2, 3, 6}
def DnV1u : Finset (Fin 9) := {1, 4, 5, 7, 8}
/-- 012 down: rim 0 2 3 4, up facets 025 0345 235. -/
def UV1d : Finset (Fin 9) := {2, 3, 6}
def DnV1d : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
theorem rimV1u_cyc : S0xCycUD s0x_S24 rimV1u UV1u DnV1u := by decide
theorem rimV1d_cyc : S0xCycUD s0x_S24 rimDB UV1d DnV1d := by decide

theorem v1_f0 (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ ⟪F.N 0, x 3 - x 6⟫) : FacLex F levV1 (fun _ => 0) 0 true := by
  have n3 : F.f 0 (x 3) < 0 := F.neg 0 3 (by decide)
  have z0 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  show LexPos3 ⟪F.N 0, x 3 - x 6⟫ ⟪F.N 0, x 0 - x 3⟫ ⟪F.N 0, x 0 - x 1⟫
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h.symm, Or.inl ?_⟩
    rw [F.inner_sub, z0]; linarith


/-- A real robustly unimodal cycle (level 1) is lexicographically robustly unimodal for any lower levels. -/
theorem robUniLex_of_robUni_fst {k : ℕ} {z w u : ZMod k → ℝ} (h : RobUni z) :
    RobUniLex (fun i => (z i, w i, u i)) := by
  intro B b c d hb hbc hcd hd
  have := h B b c d hb hbc hcd hd
  by_contra hn
  simp only [not_or] at hn
  have key : ∀ i j : ZMod k, ¬ (z j ≤ z i) → LexLt3 (z i, w i, u i) (z j, w j, u j) := fun i j h =>
    lexLt3_of_lt (not_le.1 h)
  refine this ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hh
  · exact hn.1 (key _ _ hh)
  · exact hn.2.1 (key _ _ hh)
  · exact hn.2.2.1 (key _ _ hh)
  · exact hn.2.2.2 (key _ _ hh)

/-- **V1, 012 up** (`⟪N0, x3 - x6⟫ ≥ 0`): rim `0 1 2 3 4`.  Hypotheses: the 025 letter and `RobUni` of the level-1
depths `⟪x v, x3 - x6⟫` on the rim. -/
theorem lexAny_of_v1u (F : S0xFac 9 s0x_S24 x) (h025 : 0 < ⟪F.N 2, x 3 - x 6⟫) (h0 : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hU : RobUni fun i : ZMod 5 => ⟪x (rimV1u i), x 3 - x 6⟫) : Gen.LexAny F :=
  lexAny_of_view_R F levV1 (fun _ => 0) rimV1u UV1u DnV1u [(2, 0, .pos)] h025 [(0, true)] (v1_f0 F h0) (by decide)
    (robUniLex_of_robUni_fst hU)

/-- **V1, 012 down** (`⟪N0, x3 - x6⟫ < 0`): rim `0 2 3 4`. -/
theorem lexAny_of_v1d (F : S0xFac 9 s0x_S24 x) (h025 : 0 < ⟪F.N 2, x 3 - x 6⟫) (h0 : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (hU : RobUni fun i : ZMod 4 => ⟪x (rimDB i), x 3 - x 6⟫) : Gen.LexAny F :=
  lexAny_of_view_R F levV1 (fun _ => 0) rimDB UV1d DnV1d [(2, 0, .pos), (0, 0, .neg)] ⟨h025, h0⟩ [] trivial
    (by decide) (robUniLex_of_robUni_fst hU)

/-- Both cases. -/
theorem lexAny_of_v1 (F : S0xFac 9 s0x_S24 x) (h025 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (hu : 0 ≤ ⟪F.N 0, x 3 - x 6⟫ → RobUni fun i : ZMod 5 => ⟪x (rimV1u i), x 3 - x 6⟫)
    (hd : ⟪F.N 0, x 3 - x 6⟫ < 0 → RobUni fun i : ZMod 4 => ⟪x (rimDB i), x 3 - x 6⟫) : Gen.LexAny F := by
  rcases le_or_gt 0 ⟪F.N 0, x 3 - x 6⟫ with h | h
  · exact lexAny_of_v1u F h025 h (hu h)
  · exact lexAny_of_v1d F h025 h (hd h)
/-- **L025** (identity D1): `⟪N2, x 3 - x 6⟫ = (s + α) ⟪N2, e4⟫ > 0` for `s ≤ 1`, `α < -1`. -/
theorem spa5_L025 (F : S0xFac 9 s0x_S24 x) {s t α β : ℝ} (hs : s ≤ 1) (hα : α < -1)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have z0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have z5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have n4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have i4 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by rw [F.inner_sub, z0]; linarith
  have i5 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by rw [F.inner_sub, z0, z5]; ring
  have i2 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by rw [F.inner_sub, z0, z2]; ring
  have e : x 3 - x 6 = (s • (x 4 - x 0) + t • (x 5 - x 0)) - (x 2 - x 0) +
      (α • (x 4 - x 0) + β • (x 5 - x 0)) := by
    rw [← hdec, ← hd]; abel
  rw [e]
  rw [inner_add_right, inner_sub_right (F.N 2) (s • (x 4 - x 0) + t • (x 5 - x 0)) (x 2 - x 0)]
  simp only [inner_add_right, real_inner_smul_right, i5, i2]
  nlinarith

/-- **V1 from the locus.**  `ResJ0aT` off adjacent S2 with `¬ J0TiltOK`, the S3 decomposition and `x 3 - x 0 = s e4 + t e5`:
the 025 letter holds, so V1 is a lex cell as soon as the rim `RobUni` letters (level-1 depths along `x 3 - x 6`) hold.
The rim hypotheses are explicit (not derived; spec section 2). -/
theorem spa5_v1_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hu : 0 ≤ ⟪F.N 0, x 3 - x 6⟫ → RobUni fun i : ZMod 5 => ⟪x (rimV1u i), x 3 - x 6⟫)
    (hd4 : ⟪F.N 0, x 3 - x 6⟫ < 0 → RobUni fun i : ZMod 4 => ⟪x (rimDB i), x 3 - x 6⟫) :
    Gen.LexAny F :=
  lexAny_of_v1 F (spa5_L025 F hT.1.2.1 (spa5_beta_ge_one' hT hn hNT hd).1 hd hdec) hu hd4

end Minimality.T24.OSpec
