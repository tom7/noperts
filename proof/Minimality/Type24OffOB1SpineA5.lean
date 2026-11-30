module

public import Minimality.Type24OffOB1Res

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus (job SPINEA5, Lemma SA5-T)

nopert229 notes/SPINEA5-SPEC.md sections 4 and 6.

On `ResJ0a` with the lex monotone chain `Mid = J0MidLex x e5 e4` (`e5 = x 5 - x 0`, `e4 = x 4 - x 0`), write
`x 2 - x 6 = α e4 + β e5` (S3 makes `x 2 - x 6` parallel to the plane of `0345`; here the decomposition is a
hypothesis).  If `α ≤ -1` and `β < 1`, the first tilt `rimP0 = 6 4 0 5 2` is robustly unimodal, so `J0TiltOK` holds.
The affine fact `α ≤ -1` is NOT derived (spec Let A5-S3-aff).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **Real core (ii)**: `c ≥ 0`, `q > 0`, `α ≤ -1`, `z2 - z6 = α c + β q ≥ q - c` give `β ≥ 1`. -/
theorem spa5_beta_ge_one {c q α β w : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (hα : α ≤ -1) (hw : w = α * c + β * q)
    (hmid : q - c ≤ w) : 1 ≤ β := by
  by_contra h
  push Not at h
  nlinarith [mul_pos (sub_pos.2 h) hq, mul_nonneg (by linarith : 0 ≤ -α - 1) hc]

/-- The strict pairs of the cycle `6 4 0 5 2` (positions `0..4`): all `i < j` except `(0,1)` and `(3,4)`. -/
def spa5R (i j : ZMod 5) : Bool :=
  decide (i.val < j.val) && !(decide (i = 0 ∧ j = 1)) && !(decide (i = 3 ∧ j = 4))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem spa5_key : ∀ B : ZMod 5, ∀ b : ℕ, b < 5 → ∀ c : ℕ, c < 5 → ∀ d : ℕ, d < 5 → 0 < b → b < c → c < d →
    (spa5R B (B + b) = true ∨ spa5R (B + c) (B + b) = true ∨ spa5R B (B + d) = true ∨
      spa5R (B + c) (B + d) = true) := by
  decide

theorem rimP0_0 : rimP0 0 = 6 := by decide
theorem rimP0_1 : rimP0 1 = 4 := by decide
theorem rimP0_2 : rimP0 2 = 0 := by decide
theorem rimP0_3 : rimP0 3 = 5 := by decide
theorem rimP0_4 : rimP0 4 = 2 := by decide

/-- **Core (i)**: `z4 < z0 < z5` (first level) with `z6 ≤ z4`, `z5 ≤ z2` make the rim `6 4 0 5 2` robustly unimodal. -/
theorem spa5_rob0 {B D N : ℝ³} (h64 : ⟪x 6, B⟫ ≤ ⟪x 4, B⟫) (h52 : ⟪x 5, B⟫ ≤ ⟪x 2, B⟫)
    (h40 : ⟪x 4, B⟫ < ⟪x 0, B⟫) (h05 : ⟪x 0, B⟫ < ⟪x 5, B⟫) :
    RobUniLex (fun i => (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)) := by
  have hR : ∀ i j : ZMod 5, spa5R i j = true → ⟪x (rimP0 i), B⟫ < ⟪x (rimP0 j), B⟫ := by
    have hall : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hall i with rfl | rfl | rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert h; decide) |
        (simp only [rimP0_0, rimP0_1, rimP0_2, rimP0_3, rimP0_4]; linarith)
  intro B' b c d hb hbc hcd hd
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  have := spa5_key B' b hb5 c (by omega) d hd hb hbc hcd
  have hL : ∀ i j : ZMod 5, spa5R i j = true →
      LexLt3 (⟪x (rimP0 i), B⟫, ⟪x (rimP0 i), D⟫, ⟪x (rimP0 i), N⟫)
        (⟪x (rimP0 j), B⟫, ⟪x (rimP0 j), D⟫, ⟪x (rimP0 j), N⟫) := fun i j h =>
    Or.inl (sub_pos.2 (hR i j h))
  rcases this with h | h | h | h
  · exact Or.inl (hL _ _ h)
  · exact Or.inr (Or.inl (hL _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hL _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hL _ _ h)))

/-- **`ResJ0aF_of_S3_tilt` (spec Lemma SA5-T)**: on `ResJ0a` with the lex chain `Mid`, if
`x 2 - x 6 = α e4 + β e5` with `α ≤ -1` and `β < 1` then the first tilt works: `J0TiltOK`.
(`S3` itself is not used: only the decomposition, which S3 provides.) -/
theorem ResJ0aF_of_S3_tilt {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hR : ResJ0a F s)
    (hMid : J0MidLex x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hα : α ≤ -1) (hβ : β < 1) :
    J0TiltOK F (x 5 - x 0) (x 4 - x 0) := by
  have h6 := hR.2.2.1
  -- the forward chain (the reversed chain contradicts `h6hi`)
  have hfwd : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    rcases hMid with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨by rcases a with a | a; exacts [a.le, a.1.ge], by rcases c with a | a; exacts [a.le, a.1.ge]⟩
    · exfalso
      have a' : 0 ≤ ⟪x 5 - x 2, x 5 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 5 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := max_eq_left (by linarith)
      rw [this] at h6; linarith
  obtain ⟨h46, h25⟩ := hfwd
  simp only [inner_sub_left] at h46 h25
  have hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rcases (real_inner_self_nonneg (x := x 5 - x 0)).lt_or_eq with h | h
    · exact h
    · have : x 5 - x 0 = 0 := inner_self_eq_zero.1 h.symm
      rw [this] at h6; simp at h6
  by_contra hT
  have hT0 : ¬ RobUniLex (fun i => (⟪x (rimP0 i), x 5 - x 0⟫, ⟪x (rimP0 i), x 4 - x 0⟫, ⟪x (rimP0 i), F.N 3⟫)) :=
    fun h => hT (Or.inl h)
  have hc : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc
    push Not at hc
    refine hT0 (spa5_rob0 (by linarith) (by linarith) ?_ ?_)
    · simp only [inner_sub_left] at hc ⊢; linarith
    · simp only [inner_sub_left] at hq ⊢; linarith
  have hw : ⟪x 2 - x 6, x 5 - x 0⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmid : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 6, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at h46 h25 ⊢; linarith
  have := spa5_beta_ge_one hc hq hα hw hmid
  linarith

/-- The `ResJ0aT` form: off the adjacent S2 pairs, `J0LeftT` supplies `Mid`. -/
theorem ResJ0aT_tilt_of_aff {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hα : α ≤ -1) (hβ : β < 1) :
    J0TiltOK F (x 5 - x 0) (x 4 - x 0) := by
  rcases hT.2 with h | ⟨-, -, hMid⟩
  · exact absurd h hn
  · exact ResJ0aF_of_S3_tilt hT.1 hMid hd hα hβ

/-- **`Cut_S3_a`**: a `ResJ0aF` point off adjacent S2 with `x 2 - x 6 = α e4 + β e5`, `α ≤ -1`, `β < 1` does not
exist (a contradiction by design; `ResJ0aF` contains `¬ J0TiltOK`, so this needs no hole hypothesis). -/
theorem Cut_S3_a {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hF : ResJ0aF F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) (hα : α ≤ -1) (hβ : β < 1) : False :=
  hF.1.1.2 (ResJ0aT_tilt_of_aff hF.1.1.1.toW hn hd hα hβ)

end Minimality.T24.OSpec
