module

public import Minimality.Type24OffOB1SpineA5d

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part e (job SPA5E)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5F.  Pure real lemmas (from `F1.lean`) and their geometric forms, with
`d = x 3 - x 6`, `z v = ⟪x v, d⟫`:
* `spa5_P1`, `spa5_P1_geom`: `ZP : ⟪x 5 - x 1, d⟫ > 0` and `⟪N0, d⟫ ≥ 0` (UP) give P1 `z1 < z0 ∨ z1 < z2`
  (frame at `1`: `oblX0 x 3, oblX2 x 3 > 0`, `oblX6 x 3 ≤ 1`, `oblX0, oblX2 x 5 ≥ 0`, `oblX6 x 5 > 0`);
* `spa5_N02_of_P1`, `spa5_N24_of_P1` and the geometric `spa5_N02_geom`, `spa5_N24_geom`;
* `spa5_robUni5`, `spa5_robUni4`: `RobUni` of the V1 rims from the clauses `z4 < z3`, N02, N14, N24 (UP),
  resp. `z4 < z3` and `L_dn` (DN);
* `spa5_v1_up_geom`: locus + UP + `L_up` + ZP gives `Gen.LexAny F`; `spa5_v1_dn_geom`: locus + DN + `L_dn`;
* `spa5_v3a4`: the 4-cycle `3 4 6 2` of V3a (`t > 1`); `spa5_235_sign`, `spa5_235_geom`: `⟪N6, x 0 - x 4⟫ > 0 ↔ t > 1`.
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
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Pure real lemmas -/

/-- P1 (x1 is not weakly above both x0 and x2 along d) from three affine/obtuse data.
`A = ⟪x0-x1,d⟫`, `Bq = ⟪x2-x1,d⟫`, `Cq = ⟪x6-x1,d⟫`, `dd = ⟪d,d⟫ = a3 A + b3 Bq + (c3-1) Cq`,
`z5 - z1 = a5 A + b5 Bq + c5 Cq` (frame at `1`: `x3-x1 = a3 ea + b3 eb + c3 ec`, `x5-x1 = a5 ea + b5 eb + c5 ec`). -/
theorem spa5_P1 {A Bq Cq dd a3 b3 c3 a5 b5 c5 z51 : ℝ}
    (hd : 0 < dd) (hdd : dd = a3 * A + b3 * Bq + (c3 - 1) * Cq)
    (ha3 : 0 < a3) (hb3 : 0 < b3) (hc3 : c3 ≤ 1)
    (ha5 : 0 ≤ a5) (hb5 : 0 ≤ b5) (hc5 : 0 < c5)
    (hz : z51 = a5 * A + b5 * Bq + c5 * Cq) (hpos : 0 < z51) :
    0 < A ∨ 0 < Bq := by
  by_contra h
  push Not at h
  obtain ⟨hA, hB⟩ := h
  have h1 : (c3 - 1) * Cq > 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha3.le hA, mul_nonpos_of_nonneg_of_nonpos hb3.le hB]
  have hC : Cq < 0 := by
    by_contra hC
    push Not at hC
    nlinarith [mul_nonneg (sub_nonneg.2 hc3) hC]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha5 hA, mul_nonpos_of_nonneg_of_nonpos hb5 hB,
    mul_neg_of_pos_of_neg hc5 hC]

/-- N02 from P1 (z-values along d). -/
theorem spa5_N02_of_P1 {z0 z1 z2 z3 z4 : ℝ} (h : z1 < z0 ∨ z1 < z2) :
    z4 < z0 ∨ z1 < z0 ∨ z1 < z2 ∨ z3 < z2 := by tauto

/-- N24 from P1 and `z0 < z1`. -/
theorem spa5_N24_of_P1 {z0 z1 z2 z3 z4 : ℝ} (h : z1 < z0 ∨ z1 < z2) (hL : z0 < z1) :
    z1 < z2 ∨ z3 < z2 ∨ z0 < z4 := by
  rcases h with h | h
  · exact absurd h (not_lt.2 hL.le)
  · exact Or.inl h

/-- V3a (`t > 1`): 4-cycle `3 4 6 2` along `-e4`: `RobUni` clauses from not (weakly) sepA. -/
theorem spa5_v3a4 {E3 E4 E6 E2 : ℝ}
    (h : ¬ (max E3 E6 ≤ min E4 E2 ∨ max E4 E2 ≤ min E3 E6)) :
    (E3 < E4 ∨ E3 < E2 ∨ E6 < E4 ∨ E6 < E2) ∧ (E4 < E3 ∨ E4 < E6 ∨ E2 < E3 ∨ E2 < E6) := by
  rcases not_or.1 h with ⟨h1, h2⟩
  constructor
  · by_contra hc
    simp only [not_or, not_lt] at hc
    obtain ⟨a, b, c, d⟩ := hc
    exact h2 (max_le_iff.2 ⟨le_min_iff.2 ⟨a, c⟩, le_min_iff.2 ⟨b, d⟩⟩)
  · by_contra hc
    simp only [not_or, not_lt] at hc
    obtain ⟨a, b, c, d⟩ := hc
    exact h1 (max_le_iff.2 ⟨le_min_iff.2 ⟨a, c⟩, le_min_iff.2 ⟨b, d⟩⟩)

/-- 235 facing along `x0 - x4`: `⟪N6, x0-x4⟫ = κ (t-1)/s` (`κ = -f235(x0)`). -/
theorem spa5_235_sign {κ s t : ℝ} (hκ : 0 < κ) (hs : 0 < s) : 0 < κ * (t - 1) / s ↔ 1 < t := by
  rw [div_pos_iff_of_pos_right hs, mul_pos_iff_of_pos_left hκ, sub_pos]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- The 5-rim `0 1 2 3 4` of level-1 depths is `RobUni` from `z4 < z3`, N02, N14, N24. -/
theorem spa5_robUni5 {z : ZMod 5 → ℝ} (h43 : z 4 < z 3)
    (n02 : z 4 < z 0 ∨ z 1 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2) (n14 : z 0 < z 1 ∨ z 2 < z 1 ∨ z 0 < z 4)
    (n24 : z 1 < z 2 ∨ z 3 < z 2 ∨ z 0 < z 4) : RobUni z := by
  intro B b c d hb hbc hcd hd
  have hB : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rintro ⟨h1, h2, h3, h4⟩
  interval_cases d <;> interval_cases c <;> interval_cases b <;> rcases hB B with rfl | rfl | rfl | rfl | rfl <;>
    simp [(show (((0:ZMod 5)) + 1 = 1) from by decide), (show (((0:ZMod 5)) + 2 = 2) from by decide), (show (((0:ZMod 5)) + 3 = 3) from by decide), (show (((0:ZMod 5)) + 4 = 4) from by decide), (show (((1:ZMod 5)) + 1 = 2) from by decide), (show (((1:ZMod 5)) + 2 = 3) from by decide), (show (((1:ZMod 5)) + 3 = 4) from by decide), (show (((1:ZMod 5)) + 4 = 0) from by decide), (show (((2:ZMod 5)) + 1 = 3) from by decide), (show (((2:ZMod 5)) + 2 = 4) from by decide), (show (((2:ZMod 5)) + 3 = 0) from by decide), (show (((2:ZMod 5)) + 4 = 1) from by decide), (show (((3:ZMod 5)) + 1 = 4) from by decide), (show (((3:ZMod 5)) + 2 = 0) from by decide), (show (((3:ZMod 5)) + 3 = 1) from by decide), (show (((3:ZMod 5)) + 4 = 2) from by decide), (show (((4:ZMod 5)) + 1 = 0) from by decide), (show (((4:ZMod 5)) + 2 = 1) from by decide), (show (((4:ZMod 5)) + 3 = 2) from by decide), (show (((4:ZMod 5)) + 4 = 3) from by decide)] at h1 h2 h3 h4 <;>
    rcases n02 with h | h | h | h <;> rcases n14 with k | k | k <;> rcases n24 with m | m | m <;> linarith

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedSimpArgs false in
/-- The 4-rim `0 2 3 4` (DN): `RobUni` from `z4 < z3` and `L_dn`; rim values `z 0 = z0, z 1 = z2, z 2 = z3, z 3 = z4`. -/
theorem spa5_robUni4 {z : ZMod 4 → ℝ} (h43 : z 3 < z 2) (hL : z 0 < z 1 ∨ z 0 < z 3 ∨ z 2 < z 1) :
    RobUni z := by
  intro B b c d hb hbc hcd hd
  have hB : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rintro ⟨h1, h2, h3, h4⟩
  interval_cases d <;> interval_cases c <;> interval_cases b <;> rcases hB B with rfl | rfl | rfl | rfl <;>
    simp [(show (((0:ZMod 4)) + 1 = 1) from by decide), (show (((0:ZMod 4)) + 2 = 2) from by decide), (show (((0:ZMod 4)) + 3 = 3) from by decide), (show (((1:ZMod 4)) + 1 = 2) from by decide), (show (((1:ZMod 4)) + 2 = 3) from by decide), (show (((1:ZMod 4)) + 3 = 0) from by decide), (show (((2:ZMod 4)) + 1 = 3) from by decide), (show (((2:ZMod 4)) + 2 = 0) from by decide), (show (((2:ZMod 4)) + 3 = 1) from by decide), (show (((3:ZMod 4)) + 1 = 0) from by decide), (show (((3:ZMod 4)) + 2 = 1) from by decide), (show (((3:ZMod 4)) + 3 = 2) from by decide)] at h1 h2 h3 h4 <;> rcases hL with h | h | h <;> linarith

/-! ### Geometric forms -/

/-- **P1 from ZP** (frame at `1`): UP (`⟪N0, d⟫ ≥ 0`, i.e. `oblX6 x 3 ≤ 1`) and `⟪x5 - x1, d⟫ > 0` give
`z1 < z0 ∨ z1 < z2` along `d = x3 - x6`.  The sign data come from `Type24.X0_pos` etc. -/
theorem spa5_P1_geom (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hZP : 0 < ⟪x 5 - x 1, x 3 - x 6⟫) :
    ⟪x 1, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∨ ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
  have T := type24OfFac F
  have hne : x 3 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => absurd (T.inj h) (by decide))
  have hdd : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 hne
  have e3 := inner_rep F 3 (x 3 - x 6)
  have e5 := inner_rep F 5 (x 3 - x 6)
  have e6 : ⟪x 3 - x 6, x 3 - x 6⟫ = ⟪x 3 - x 1, x 3 - x 6⟫ - ⟪x 6 - x 1, x 3 - x 6⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have hf := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at hf
  have hc3 : oblX6 x 3 ≤ 1 := by
    have h := F.inner_sub 0 3 6
    have hneg := F.neg 0 6 (by decide)
    by_contra hc
    push Not at hc
    nlinarith
  have key := spa5_P1 (A := ⟪x 0 - x 1, x 3 - x 6⟫) (Bq := ⟪x 2 - x 1, x 3 - x 6⟫)
    (Cq := ⟪x 6 - x 1, x 3 - x 6⟫) (dd := ⟪x 3 - x 6, x 3 - x 6⟫)
    (a3 := oblX0 x 3) (b3 := oblX2 x 3) (c3 := oblX6 x 3) (a5 := oblX0 x 5) (b5 := oblX2 x 5)
    (c5 := oblX6 x 5) (z51 := ⟪x 5 - x 1, x 3 - x 6⟫) hdd (by rw [e6, e3]; ring)
    (T.X0_pos (by decide)) (T.X2_pos (by decide)) hc3 (T.X0_pos (by decide)).le (T.X2_pos (by decide)).le
    (T.X6_pos (by decide)) e5 hZP
  simp only [inner_sub_left] at key
  rcases key with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- N02 along `d = x3 - x6`, from ZP and UP. -/
theorem spa5_N02_geom (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hZP : 0 < ⟪x 5 - x 1, x 3 - x 6⟫) :
    ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∨ ⟪x 1, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∨
      ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∨ ⟪x 3, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ :=
  spa5_N02_of_P1 (spa5_P1_geom F h0 hZP)

/-- N24 along `d = x3 - x6`, from ZP, UP and `z0 < z1`. -/
theorem spa5_N24_geom (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hZP : 0 < ⟪x 5 - x 1, x 3 - x 6⟫) (hL : ⟪x 0, x 3 - x 6⟫ < ⟪x 1, x 3 - x 6⟫) :
    ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∨ ⟪x 3, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∨
      ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ :=
  spa5_N24_of_P1 (spa5_P1_geom F h0 hZP) hL

/-- **235 sign** (geometric): with `x3 - x0 = s e4 + t e5`, `s > 0`: `⟪N6, x0 - x4⟫ = (-f235(x0)) (t-1)/s`, so
235 faces along `x0 - x4` iff `t > 1`. -/
theorem spa5_235_geom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 6, x 0 - x 4⟫ = (-F.f 6 (x 0)) * (t - 1) / s ∧ 0 < -F.f 6 (x 0) ∧
      (0 < ⟪F.N 6, x 0 - x 4⟫ ↔ 1 < t) := by
  have n0 := F.neg 6 0 (by decide)
  have n4 := F.neg 6 4 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  have h3 := congrArg (fun w => ⟪F.N 6, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h3
  rw [z3, z5] at h3
  have e : ⟪F.N 6, x 0 - x 4⟫ = (-F.f 6 (x 0)) * (t - 1) / s := by
    rw [F.inner_sub, eq_div_iff hs.ne']
    nlinarith
  exact ⟨e, by linarith, by rw [e]; exact spa5_235_sign (by linarith) hs⟩

/-- **V1, UP, from the locus** (spec SPINEA5F): `ResJ0aT` off adjacent S2 with `¬J0TiltOK`, the S3 decompositions,
`⟪N0, d⟫ ≥ 0`, `L_up : z0 < z4 ∨ z0 < z1` and `ZP : ⟪x5 - x1, d⟫ > 0` (explicit hypotheses, not derived) give the lex
cell `Gen.LexAny F`.  `d = x3 - x6`; the rim `RobUni` is discharged from `z4 < z3` (`spa5_z43_geom`), N14 (from `L_up`),
N02 and N24 (from P1, `spa5_P1_geom`). -/
theorem spa5_v1_up_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (hUP : 0 ≤ ⟪F.N 0, x 3 - x 6⟫)
    (hL : ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 1, x 3 - x 6⟫)
    (hZP : 0 < ⟪x 5 - x 1, x 3 - x 6⟫) : Gen.LexAny F := by
  have h43 := spa5_z43_geom hT hn hd ht hst hdec
  have P1 := spa5_P1_geom F hUP hZP
  refine spa5_v1_geom hT hn hNT hd hdec (fun _ => ?_) (fun h => absurd h (not_lt.2 hUP))
  refine spa5_robUni5 (z := fun i : ZMod 5 => ⟪x (rimV1u i), x 3 - x 6⟫) h43 (spa5_N02_of_P1 P1) ?_ ?_
  · rcases hL with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rcases hL with h | h
    · exact Or.inr (Or.inr h)
    · exact spa5_N24_of_P1 P1 h

/-- **V1, DN, from the locus**: `⟪N0, d⟫ < 0` and `L_dn : z0 < z2 ∨ z0 < z4 ∨ z3 < z2` (plane letters) give
`Gen.LexAny F` (clause B from `z4 < z3`). -/
theorem spa5_v1_dn_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (hDN : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (hL : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∨
      ⟪x 3, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) : Gen.LexAny F := by
  have h43 := spa5_z43_geom hT hn hd ht hst hdec
  exact spa5_v1_geom hT hn hNT hd hdec (fun h => absurd h (not_le.2 hDN)) (fun _ =>
    spa5_robUni4 (z := fun i : ZMod 4 => ⟪x (rimDB i), x 3 - x 6⟫) h43 hL)

end Minimality.T24.OSpec
