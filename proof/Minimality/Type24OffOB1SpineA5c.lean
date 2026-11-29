module

public import Minimality.Type24OffOB1SpineA5b

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0c locus (job SPINEA5C)

The mirror of `spa5_beta_ge_one'` / `Cut_S3_a'` under `π24 = (2 6)(4 5)`, proved by copying the J0a argument with
the roles of `e4 = x 4 - x 0` and `e5 = x 5 - x 0` swapped (a literal transport through `Sym.sym24` would have to
move `ResJ0cT`, `J0LeftT`, `Q45S2AdjJ0` and `J0TiltOK`, which is longer).  With `x 2 - x 6 = α e4 + β e5` the mirrored
coordinates are `x 6 - x 2 = (-β) e5 + (-α) e4`, so the J0a conclusion `α' < -1 ∧ 1 ≤ β'` reads `1 < β ∧ α ≤ -1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Mirror of `spa5_sum_neg`: `0 < kOm` forces `0 < α + β`. -/
theorem spa5_sum_pos (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hk : 0 < kOm x) : 0 < α + β := by
  have hpos := spa5_Om_D_pos F
  unfold kOm at hk
  rw [spa5_kJ hd] at hk
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 h) hpos.le]

/-- The strict pairs of the reversed cycle (`6 4 0 5 2` read downwards). -/
def spa5Rc (i j : ZMod 5) : Bool := spa5R j i

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem spa5_keyc : ∀ B : ZMod 5, ∀ b : ℕ, b < 5 → ∀ c : ℕ, c < 5 → ∀ d : ℕ, d < 5 → 0 < b → b < c → c < d →
    (spa5Rc B (B + b) = true ∨ spa5Rc (B + c) (B + b) = true ∨ spa5Rc B (B + d) = true ∨
      spa5Rc (B + c) (B + d) = true) := by
  decide

/-- Mirror of `spa5_rob0`: `z4 ≤ z6`, `z2 ≤ z5`, `z5 < z0 < z4` make the rim `6 4 0 5 2` robustly unimodal. -/
theorem spa5_rob0c {B D N : ℝ³} (h46 : ⟪x 4, B⟫ ≤ ⟪x 6, B⟫) (h25 : ⟪x 2, B⟫ ≤ ⟪x 5, B⟫)
    (h50 : ⟪x 5, B⟫ < ⟪x 0, B⟫) (h04 : ⟪x 0, B⟫ < ⟪x 4, B⟫) :
    RobUniLex (fun i => (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)) := by
  have hR : ∀ i j : ZMod 5, spa5Rc i j = true → ⟪x (rimP0 i), B⟫ < ⟪x (rimP0 j), B⟫ := by
    have hall : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hall i with rfl | rfl | rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert h; decide) |
        (simp only [rimP0_0, rimP0_1, rimP0_2, rimP0_3, rimP0_4]; linarith)
  intro B' b c d hb hbc hcd hd
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  have := spa5_keyc B' b hb5 c (by omega) d hd hb hbc hcd
  have hL : ∀ i j : ZMod 5, spa5Rc i j = true →
      LexLt3 (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)
        (⟪x (rimP0 j), B⟫, ⟪x (rimP0 j), D⟫, ⟪x (rimP0 j), N⟫) := fun i j h =>
    Or.inl (sub_pos.2 (hR i j h))
  rcases this with h | h | h | h
  · exact Or.inl (hL _ _ h)
  · exact Or.inr (Or.inl (hL _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hL _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hL _ _ h)))

/-- **`spa5_beta_ge_one_c'`**: the J0c mirror of `spa5_beta_ge_one'`: `α ≤ -1` and `1 < β`. -/
theorem spa5_beta_ge_one_c' {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hT : ResJ0cT F t)
    (hn : ¬ Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (hNT : ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0))
    {α β : ℝ} (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : α ≤ -1 ∧ 1 < β := by
  have hMid : J0MidLex x (x 4 - x 0) (x 5 - x 0) := by
    rcases hT.2 with h | ⟨-, -, -, hMid⟩
    · exact absurd h hn
    · exact hMid
  have h2 := hT.1.2.2.1
  have hfwd : 0 ≤ ⟪x 5 - x 2, x 4 - x 0⟫ ∧ 0 ≤ ⟪x 4 - x 5, x 4 - x 0⟫ ∧ 0 ≤ ⟪x 6 - x 4, x 4 - x 0⟫ := by
    rcases hMid with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exfalso
      have a' : 0 ≤ ⟪x 4 - x 6, x 4 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 5 - x 4, x 4 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 2 - x 5, x 4 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ := max_eq_right (by linarith)
      rw [this] at h2; linarith
    · exact ⟨by rcases a with a | a; exacts [a.le, a.1.ge], by rcases b with a | a; exacts [a.le, a.1.ge],
        by rcases c with a | a; exacts [a.le, a.1.ge]⟩
  obtain ⟨h25, h54, h46⟩ := hfwd
  simp only [inner_sub_left] at h25 h54 h46
  have hq : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rcases (real_inner_self_nonneg (x := x 4 - x 0)).lt_or_eq with h | h
    · exact h
    · have : x 4 - x 0 = 0 := inner_self_eq_zero.1 h.symm
      rw [this] at h2; simp at h2
  have hc : 0 ≤ ⟪x 5 - x 0, x 4 - x 0⟫ := by
    by_contra hc
    push Not at hc
    refine hNT (Or.inl (spa5_rob0c (by linarith) (by linarith) ?_ ?_))
    · simp only [inner_sub_left] at hc ⊢; linarith
    · simp only [inner_sub_left] at hq ⊢; linarith
  have hcq : ⟪x 5 - x 0, x 4 - x 0⟫ ≤ ⟪x 4 - x 0, x 4 - x 0⟫ := by
    simp only [inner_sub_left] at hq hc ⊢; linarith
  have hd' : x 6 - x 2 = (-β) • (x 5 - x 0) + (-α) • (x 4 - x 0) := by
    have : x 6 - x 2 = -(x 2 - x 6) := by abel
    rw [this, hd]; module
  have hw : ⟪x 6 - x 2, x 4 - x 0⟫ = (-β) * ⟪x 5 - x 0, x 4 - x 0⟫ + (-α) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [hd', inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmid : ⟪x 4 - x 0, x 4 - x 0⟫ - ⟪x 5 - x 0, x 4 - x 0⟫ ≤ ⟪x 6 - x 2, x 4 - x 0⟫ := by
    simp only [inner_sub_left] at h25 h46 ⊢; linarith
  have hs : -β + -α < 0 := by linarith [spa5_sum_pos F hd hT.1.1]
  have := spa5_ab hc hcq hq hs hw hmid
  constructor <;> linarith [this.1, this.2]

/-- **`Cut_S3_c'`**: a `ResJ0cF` point off adjacent S2 with `x 2 - x 6 = α e4 + β e5` has `α ≤ -1`; so `-1 < α` is
impossible (a contradiction by design). -/
theorem Cut_S3_c' {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hF : ResJ0cF F t)
    (hn : ¬ Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hα : -1 < α) : False := by
  have := (spa5_beta_ge_one_c' hF.1.1.1 hn hF.1.1.2 hd).1
  linarith

end Minimality.T24.OSpec
