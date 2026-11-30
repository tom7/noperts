module

public import Minimality.Type24OffOB1SpineA5t
public import Minimality.Type24OffOB1SpineA5p

/-!
# Type 24 off-`OB1`, A5 / S3, `J0d`: the `pi24` mirror of the closed `J0b` cell (job J0D-MIRROR)

`spa5d_resJ0dU` / `spa5d_resJ0dF` transport `spa5b_cell'` (Type24OffOB1SpineA5t) through `sym24 F` as SpineA5p does for
`J0c`: the `J0d` residue gives `Q45S2AdjJ0 x (x3 - x5) (x5 - x0) ∨ Gen.LexAny F`.  Extra hypothesis `hS4m :
¬ Q45S4LocusJ0 (sym24 F)`: `ResJ0dT` carries `¬ Q45S4LocusJ0 F`, which on S3 is a different locus (x6 vs x2); `spa5b_S3f`
uses its mirror at `lam = 0`.  `tilt_mirror'`, `adj_mirror'`, `s2_mirror'` generalize the SpineA5p mirror lemmas to any `B`, `D`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell Minimality.T24.Sym
open Minimality.T24.ViewGen

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `tilt_mirror` for arbitrary test vectors. -/
theorem tilt_mirror' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (B D : ℝ³) (h : ¬ J0TiltOK F B D) :
    ¬ J0TiltOK (sym24 F) B D := by
  intro hc
  apply h
  have n3 : (sym24 F).N 3 = F.N 3 := rfl
  have hr0 : ∀ i : ZMod 5, pi24 (rimP0 i) = rimP0 (4 - i) := by decide
  have hr3 : ∀ i : ZMod 5, pi24 (rimP3 i) = rimP3 (4 - i) := by decide
  unfold J0TiltOK at hc ⊢
  rcases hc with hc | hc
  · left
    refine robUniLex_reflect' 4 ?_
    convert hc using 2 with i
    simp only [Function.comp_apply, hr0, n3]
  · right
    refine robUniLex_reflect' 4 ?_
    convert hc using 2 with i
    simp only [Function.comp_apply, hr3, n3]

/-- Adjacent S2 pair for the mirrored shape gives one for the original (same test vectors). -/
theorem adj_mirror' (x : Fin 7 → ℝ³) (B D : ℝ³) (h : Q45S2AdjJ0 (x ∘ pi24) B D) : Q45S2AdjJ0 x B D := by
  obtain ⟨i, h1, h2⟩ := h
  have e : (2 - i) + 1 = 3 - i := by ring
  have e2 : 3 - (i + 1) = 2 - i := by ring
  rw [q_comp, q_comp, e2] at h1 h2
  have k : ∀ (a b B : ℝ³), ⟪a - b, B⟫ = -⟪b - a, B⟫ := fun a b B => by
    rw [← inner_neg_left, neg_sub]
  refine ⟨2 - i, ?_, ?_⟩
  · rw [e, k, h1, neg_zero]
  · rw [e, k, h2, neg_zero]

/-- `¬ S2` locus mirror, direction pair `(B, D)` fixed. -/
theorem s2_mirror' (x : Fin 7 → ℝ³) (B D : ℝ³)
    (h : ¬ ¬ (∀ i j : ZMod 4, i ≠ j →
      ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0 ∨
      ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0)) :
    ¬ ¬ (∀ i j : ZMod 4, i ≠ j →
      ⟪quad ((x ∘ pi24) 6) ((x ∘ pi24) 4) ((x ∘ pi24) 5) ((x ∘ pi24) 2) i -
        quad ((x ∘ pi24) 6) ((x ∘ pi24) 4) ((x ∘ pi24) 5) ((x ∘ pi24) 2) j, B⟫ ≠ 0 ∨
      ⟪quad ((x ∘ pi24) 6) ((x ∘ pi24) 4) ((x ∘ pi24) 5) ((x ∘ pi24) 2) i -
        quad ((x ∘ pi24) 6) ((x ∘ pi24) 4) ((x ∘ pi24) 5) ((x ∘ pi24) 2) j, D⟫ ≠ 0) := by
  rw [not_not] at h ⊢
  intro i j hij
  have := h (3 - i) (3 - j) (fun e => hij (sub_right_injective e))
  rw [q_comp, q_comp]
  exact this

/-- **J0d residue after the tilt, mirror of `spa5b_resJ0bU`.** The mirror of `ResJ0bT` carries `¬ Q45S4LocusJ0 (sym24 F)`
(the S4 locus on the other far vertex), which is not implied by `ResJ0dT`; it is the extra hypothesis `hS4m`. -/
theorem spa5d_resJ0dU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0dU F t)
    (hS4m : ¬ Q45S4LocusJ0 (sym24 F))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 5 * oblX2 x 3 - oblX0 x 3 * oblX2 x 5 < 0)
    (b4 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) ∨ Gen.LexAny F := by
  by_cases hn : Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0)
  · exact Or.inl hn
  refine Or.inr ?_
  obtain ⟨⟨⟨hk, ht1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  obtain ⟨hS2, hnP, hnS4, hMid⟩ : ¬ Q45S2LocusJ0_e35 x ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧
      J0MidLex x (x 3 - x 5) (x 5 - x 0) := hleft.resolve_left hn
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hloc with h | h | h
    · exact h
    · exact absurd h hnS4
    · exact absurd h hS2
  have hS3' : (sym24 F).f 3 ((x ∘ pi24) 2) = (sym24 F).f 3 ((x ∘ pi24) 6) := hS3.symm
  have hk' : kOm (x ∘ pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
  have hin' : min ⟪(x ∘ pi24) 6, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ ⟪(x ∘ pi24) 5, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ <
      max ⟪(x ∘ pi24) 4, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ ⟪(x ∘ pi24) 2, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ := by
    show min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ < max ⟪x 5, x 3 - x 5⟫ ⟪x 6, x 3 - x 5⟫
    rw [max_comm]; exact hin
  have hMid' : J0MidLex (x ∘ pi24) (x 3 - x 5) (x 5 - x 0) := hMid.symm
  have hT' : ResJ0bT (sym24 F) t :=
    ⟨⟨hk', ht1, hin', Or.inl hS3'⟩, Or.inr ⟨s2_mirror' x _ _ hS2, pairOff_mirror F hnP, hS4m, hMid'⟩⟩
  have hdec' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hdec, add_comm]
  have hn' : ¬ Q45S2AdjJ0 (x ∘ pi24) ((x ∘ pi24) 3 - (x ∘ pi24) 4) ((x ∘ pi24) 4 - (x ∘ pi24) 0) :=
    fun h => hn (adj_mirror' x _ _ h)
  have h := spa5b_cell' (F := sym24 F) (s := t) (t := s) hT' hn' hdec' hs
    (by rw [oblX0_comp_pi24_4]; exact h5) (by rw [oblX0_comp_pi24_5]; exact h4)
    (by rw [omega3_comp_pi24]; exact hω)
    (by simp only [oblX0_comp_pi24, oblX6_comp_pi24]; exact b1)
    (by simp only [oblX0_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5]; exact b4)
  exact lexAny_sym F h

theorem spa5d_resJ0dF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0dF F t)
    (hS4m : ¬ Q45S4LocusJ0 (sym24 F))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 5 * oblX2 x 3 - oblX0 x 3 * oblX2 x 5 < 0)
    (b4 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) ∨ Gen.LexAny F :=
  spa5d_resJ0dU hF.1.1 hS4m hdec hs h4 h5 hω b1 b4

end Minimality.T24.OSpec
