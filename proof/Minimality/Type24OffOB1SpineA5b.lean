module

public import Minimality.Type24OffOB1SpineA5
public import Minimality.Type24NxSign
public import Minimality.Type24Cell

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part b (job SPINEA5B)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5B, items I1-I4 and `Cut_S3_a'`.
With `e4 = x 4 - x 0`, `e5 = x 5 - x 0`, `x 2 - x 6 = α e4 + β e5`:
* `spa5_kJ`  : `kJ = (α + β) · det3 e4 e5 (x 6 - x 0)`;
* `spa5_Om_D_pos` : `Ω · det3 e4 e5 (x 6 - x 0) > 0` (any `F : S0xFac`);
* `spa5_sum_neg` : `kOm < 0 → α + β < 0`;
* `spa5_ab` : the real core, `α < -1` and `1 ≤ β`;
* `Cut_S3_a'` : `Cut_S3_a` without the hypothesis `α ≤ -1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **I1**: `kJ = (α + β) · D`, `D = det3 e4 e5 (x 6 - x 0)`. -/
theorem spa5_kJ {α β : ℝ} (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = (α + β) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
  rw [hd]
  simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem spa5_split_det3 (a b c : ℝ³) : Split.det3 a b c = det3 a b c := by
  simp only [Split.det3, det3_expand]

/-- **I2**: `Ω · D > 0` for every `S0xFac`. -/
theorem spa5_Om_D_pos (F : S0xFac 9 s0x_S24 x) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hΩ := omega_ne_zero F
  have hnx := Minimality.T24.A20.nx_neg F
  have hp : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hr : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have e4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have e5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hp' : ⟪F.N 3, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith
  have hr' : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith
  have key := Minimality.T24.Cell.det3_mul_inner_of_perp (F.N 3) (x 4 - x 0) (x 5 - x 0) (x 1 - x 0)
    (x 6 - x 0) e4 e5
  have hΩ' : det24 x = det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det24, vol3, det3_expand, PiLp.sub_apply]; ring
  have fr : ∀ v : Fin 7, x v - x 0 = (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := fun v => by
    have h := T.rep v
    linear_combination (norm := module) h
  have f6 : x 6 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by
    module
  have f1 : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  have hD := Minimality.T24.M4.det3_frame x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5 - 1)
    (oblX2 x 5) (oblX6 x 5) (-1) 0 1
  have hE := Minimality.T24.M4.det3_frame x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5 - 1)
    (oblX2 x 5) (oblX6 x 5) (-1) 0 0
  rw [← fr 4, ← fr 5, ← f6, hΩ'] at hD
  rw [← fr 4, ← fr 5, ← f1, hΩ'] at hE
  simp only [spa5_split_det3] at key
  rw [hE] at key
  set Ω := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  have hK : 0 < -(oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5) := by linarith
  have hΩ2 : 0 < Ω * Ω := mul_self_pos.2 hΩ
  have h1 : Ω * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) * ⟪F.N 3, x 1 - x 0⟫ =
      (-(oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)) * (Ω * Ω) * ⟪F.N 3, x 6 - x 0⟫ := by
    linear_combination Ω * key
  have h2 : (-(oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)) * (Ω * Ω) * ⟪F.N 3, x 6 - x 0⟫ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hK hΩ2) hr'
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg hp'.le]

/-- **I3**: `kOm < 0` forces `α + β < 0`. -/
theorem spa5_sum_neg (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hk : kOm x < 0) : α + β < 0 := by
  have hpos := spa5_Om_D_pos F
  unfold kOm at hk
  rw [spa5_kJ hd] at hk
  by_contra h
  push Not at h
  nlinarith [mul_nonneg h hpos.le]

/-- **I4** (pure reals): `0 ≤ c ≤ q`, `α + β < 0` and `q - c ≤ α c + β q` give `α < -1` and `1 ≤ β`. -/
theorem spa5_ab {c q α β w : ℝ} (hc : 0 ≤ c) (hcq : c ≤ q) (hq : 0 < q) (hs : α + β < 0)
    (hw : w = α * c + β * q) (hm : q - c ≤ w) : α < -1 ∧ 1 ≤ β := by
  have hα : α < -1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : 0 ≤ α + 1) (sub_nonneg.2 hcq), mul_pos (neg_pos.2 hs) hq]
  refine ⟨hα, ?_⟩
  by_contra h
  push Not at h
  nlinarith [mul_pos (sub_pos.2 h) hq, mul_nonneg (by linarith : 0 ≤ -α - 1) hc]

/-- **`spa5_beta_ge_one'`**: on `ResJ0aT` off adjacent S2, with `¬ J0TiltOK` and the decomposition
`x 2 - x 6 = α e4 + β e5`: `α < -1` and `1 ≤ β` (no hypothesis on `α`; `Mid` comes from `J0LeftT`). -/
theorem spa5_beta_ge_one' {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0))
    {α β : ℝ} (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : α < -1 ∧ 1 ≤ β := by
  have hMid : J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | ⟨-, -, hMid⟩
    · exact absurd h hn
    · exact hMid
  have h6 := hT.1.2.2.1
  have hfwd : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 5 - x 4, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    rcases hMid with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨by rcases a with a | a; exacts [a.le, a.1.ge], by rcases b with a | a; exacts [a.le, a.1.ge],
        by rcases c with a | a; exacts [a.le, a.1.ge]⟩
    · exfalso
      have a' : 0 ≤ ⟪x 5 - x 2, x 5 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 5 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := max_eq_left (by linarith)
      rw [this] at h6; linarith
  obtain ⟨h46, h45, h25⟩ := hfwd
  simp only [inner_sub_left] at h46 h45 h25
  have hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rcases (real_inner_self_nonneg (x := x 5 - x 0)).lt_or_eq with h | h
    · exact h
    · have : x 5 - x 0 = 0 := inner_self_eq_zero.1 h.symm
      rw [this] at h6; simp at h6
  have hc : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc
    push Not at hc
    refine hNT (Or.inl (spa5_rob0 (by linarith) (by linarith) ?_ ?_))
    · simp only [inner_sub_left] at hc ⊢; linarith
    · simp only [inner_sub_left] at hq ⊢; linarith
  have hcq : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hq hc ⊢; linarith
  have hw : ⟪x 2 - x 6, x 5 - x 0⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmid : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 6, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at h46 h25 ⊢; linarith
  exact spa5_ab hc hcq hq (spa5_sum_neg F hd hT.1.1) hw hmid

/-- **`Cut_S3_a'`**: `Cut_S3_a` without the hypothesis `α ≤ -1`.  A `ResJ0aF` point off adjacent S2 with
`x 2 - x 6 = α e4 + β e5` has `1 ≤ β`; so `β < 1` is impossible (a contradiction by design). -/
theorem Cut_S3_a' {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hF : ResJ0aF F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hβ : β < 1) : False := by
  have := (spa5_beta_ge_one' hF.1.1.1.toW hn hF.1.1.2 hd).2
  linarith

end Minimality.T24.OSpec
