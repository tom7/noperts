module

public import Minimality.Type24OB1FootRows

/-!
# Type24CrownBox

Type 24 OB1 crown box (OB1-CROWN-BOX.md, Lemma D): for the four-cycle depth row (1, sp - t kp, -t, sq - t kq) of a dominant rim at an apex foot (t >= 0), a low top (sp <= 1 or sq <= 1) with one kappa <= 1 gives strict unimodality (cb_four_unimodal); contrapositive crown box: a crown forces t kp < sp - 1 and t kq < sq - 1 (cb_four_crown_box).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Minimality Minimality.T24.Foot

namespace Minimality.T24.CrownBox

/-- Depth row of a dominant rim at a foot (apex depth 0): `(1, sp - t kp, -t, sq - t kq)`. -/
def zrow (sp sq kp kq t : ℝ) : ZMod 4 → ℝ := ![1, sp - t * kp, -t, sq - t * kq]

/-- hn (some diagonal pair is ordered one way) for the depth row `(1, sp - t kp, -t, sq - t kq)`;
needs `t ≥ 0`, `0 ≤ s`, one top with `kappa ≤ 1`, and the two adjacent distinctness facts. -/
theorem cb_hn {sp sq kp kq t : ℝ} (ht : 0 ≤ t) (hsp : 0 ≤ sp) (hsq : 0 ≤ sq)
    (d12 : sp - t * kp ≠ -t) (d32 : sq - t * kq ≠ -t) (hK : kp ≤ 1 ∨ kq ≤ 1) :
    (1 : ℝ) < sp - t * kp ∨ (1 : ℝ) < sq - t * kq ∨ -t < sp - t * kp ∨ -t < sq - t * kq := by
  rcases hK with hk | hk
  · have := mul_nonneg ht (sub_nonneg.2 hk)
    right; right; left
    exact lt_of_le_of_ne (by nlinarith) (Ne.symm d12)
  · have := mul_nonneg ht (sub_nonneg.2 hk)
    right; right; right
    exact lt_of_le_of_ne (by nlinarith) (Ne.symm d32)

/-- hp: a top below the apex-side `1`, from `s ≤ 1`, `t, kappa ≥ 0`, distinctness from `1`. -/
theorem cb_hp {s k t : ℝ} (h : s - t * k ≤ 1) (d : s - t * k ≠ 1) :
    s - t * k < 1 := lt_of_le_of_ne h d

theorem cb_four_unimodal {sp sq kp kq t : ℝ} (ht : 0 ≤ t) (hkp : 0 ≤ kp) (hkq : 0 ≤ kq)
    (hsp : 0 ≤ sp) (hsq : 0 ≤ sq) (hinj : Function.Injective (zrow sp sq kp kq t))
    (hlow : sp ≤ 1 ∨ sq ≤ 1) (hK : kp ≤ 1 ∨ kq ≤ 1) :
    StrictUnimodal (zrow sp sq kp kq t) := by
  have e : ∀ a b : ZMod 4, zrow sp sq kp kq t a = zrow sp sq kp kq t b → a = b :=
    fun a b h => hinj h
  have n01 : sp - t * kp ≠ 1 := fun h => by
    have := e 1 0 (by simpa [zrow] using h); revert this; decide
  have n03 : sq - t * kq ≠ 1 := fun h => by
    have := e 3 0 (by simpa [zrow] using h); revert this; decide
  have n12 : sp - t * kp ≠ -t := fun h => by
    have := e 1 2 (by simpa [zrow] using h); revert this; decide
  have n32 : sq - t * kq ≠ -t := fun h => by
    have := e 3 2 (by simpa [zrow] using h); revert this; decide
  refine frow_su4 hinj ?_ ?_
  · have := cb_hn ht hsp hsq n12 n32 hK
    simpa [zrow] using this
  · rcases hlow with h | h
    · have := cb_hp (by nlinarith [mul_nonneg ht hkp]) n01
      left; simpa [zrow] using this
    · have := cb_hp (by nlinarith [mul_nonneg ht hkq]) n03
      right; left; simpa [zrow] using this

theorem cb_four_crown_box {sp sq kp kq t : ℝ} (ht : 0 ≤ t)
    (hsp : 0 ≤ sp) (hsq : 0 ≤ sq) (hinj : Function.Injective (zrow sp sq kp kq t))
    (hK : kp ≤ 1 ∨ kq ≤ 1) (hn : ¬ StrictUnimodal (zrow sp sq kp kq t)) :
    t * kp < sp - 1 ∧ t * kq < sq - 1 := by
  have e : ∀ a b : ZMod 4, zrow sp sq kp kq t a = zrow sp sq kp kq t b → a = b :=
    fun a b h => hinj h
  have n01 : sp - t * kp ≠ 1 := fun h => by
    have := e 1 0 (by simpa [zrow] using h); revert this; decide
  have n03 : sq - t * kq ≠ 1 := fun h => by
    have := e 3 0 (by simpa [zrow] using h); revert this; decide
  have n12 : sp - t * kp ≠ -t := fun h => by
    have := e 1 2 (by simpa [zrow] using h); revert this; decide
  have n32 : sq - t * kq ≠ -t := fun h => by
    have := e 3 2 (by simpa [zrow] using h); revert this; decide
  constructor
  · by_contra h
    apply hn
    refine frow_su4 hinj ?_ ?_
    · simpa [zrow] using cb_hn ht hsp hsq n12 n32 hK
    · left; simpa [zrow] using cb_hp (by linarith) n01
  · by_contra h
    apply hn
    refine frow_su4 hinj ?_ ?_
    · simpa [zrow] using cb_hn ht hsp hsq n12 n32 hK
    · right; left; simpa [zrow] using cb_hp (by linarith) n03

/-- Satisfiability: `t = 0, kp = kq = 1/2, sp = 9/10, sq = 8/5` is injective and unimodal. -/
example : StrictUnimodal (zrow (9/10) (8/5) (1/2) (1/2) 0) := by
  refine cb_four_unimodal le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [zrow] at h ⊢ <;> first | rfl | (exfalso; norm_num [zrow] at h)

end Minimality.T24.CrownBox
