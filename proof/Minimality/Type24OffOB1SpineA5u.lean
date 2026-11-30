module

public import Minimality.Type24OffOB1SpineA5t
public import Minimality.Type24OffOB1SpineA5p

/-!
# Type 24 off-`OB1`, A5 / S3, `J0d`: the `pi24` mirror of the closed `J0b` cell (job J0D-MIRROR)

`spa5d_resJ0dU` / `spa5d_resJ0dF` transport `spa5b_cell'` (Type24OffOB1SpineA5t) through `sym24 F` as SpineA5p does for
`J0c`: the `J0d` residue gives `Q45S2AdjJ0 x (x3 - x5) (x5 - x0) ∨ Gen.LexAny F`.  Extra hypothesis `hv' : ∀ h, x 2 - x 5 ≠ h • F.N 3`
(remaining special position: x2 directly over x5 along N3, codim >= 2 on S3): `ResJ0dT` carries `¬ Q45S4LocusJ0 F`,
which on S3 is a different locus (x6 vs x2); `spa5b_S3f` needs the mirror of `hv` at `lam = 0`.  `tilt_mirror'`, `adj_mirror'`, `s2_mirror'` generalize the SpineA5p mirror lemmas to any `B`, `D`.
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
(the S4 locus on the other far vertex), not implied by `ResJ0dT`; only its consequence on S3 is used, the extra
hypothesis `hv'`: x2 directly over x5 along N3 (the mirror of `x 6 - x 4 = h N3`; `(sym24 F).N 3 = F.N 3`). -/
theorem spa5d_resJ0dU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0dU F t)
    (hv' : ∀ h : ℝ, x 2 - x 5 ≠ h • F.N 3)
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
  have hv'' : ∀ h : ℝ, (x ∘ pi24) 6 - (x ∘ pi24) 4 ≠ h • (sym24 F).N 3 := fun h => by
    have n3 : (sym24 F).N 3 = F.N 3 := rfl
    rw [n3]; exact hv' h
  have hdec' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hdec, add_comm]
  have h := spa5b_cell_v (F := sym24 F) (s := t) (t := s) hk' ht1 hS3' (s2_mirror' x _ _ hS2)
    (pairOff_mirror F hnP) hMid' hv'' hdec' hs
    (by rw [oblX0_comp_pi24_4]; exact h5) (by rw [oblX0_comp_pi24_5]; exact h4)
    (by rw [omega3_comp_pi24]; exact hω)
    (by simp only [oblX0_comp_pi24, oblX6_comp_pi24]; exact b1)
    (by simp only [oblX0_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5]; exact b4)
  exact lexAny_sym F h

theorem spa5d_resJ0dF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0dF F t)
    (hv' : ∀ h : ℝ, x 2 - x 5 ≠ h • F.N 3)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 5 * oblX2 x 3 - oblX0 x 3 * oblX2 x 5 < 0)
    (b4 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) ∨ Gen.LexAny F :=
  spa5d_resJ0dU hF.1.1 hv' hdec hs h4 h5 hω b1 b4


/-- **`x2` directly over `x5` along `N3` is the adjacent S2 pair `52`** (job J0D-HV): the rim difference `x5 - x2` is a
multiple of `N3`, which is orthogonal to the face plane `0345`. -/
theorem s2adj52_of_N3 (F : S0xFac 9 s0x_S24 x) {h : ℝ} (hh : x 2 - x 5 = h • F.N 3) :
    Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) := by
  obtain ⟨c3, c4, c5⟩ := type24_quad_coplanar F
  have e : quad (x 6) (x 4) (x 5) (x 2) 2 - quad (x 6) (x 4) (x 5) (x 2) (2 + 1) = (-h) • F.N 3 := by
    have q2 : quad (x 6) (x 4) (x 5) (x 2) 2 = x 5 := rfl
    have q3 : quad (x 6) (x 4) (x 5) (x 2) (2 + 1) = x 2 := rfl
    rw [q2, q3, neg_smul, ← hh]; abel
  refine ⟨2, ?_, ?_⟩ <;> rw [e, real_inner_smul_left]
  · have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_right, c3, c5]; ring
  · rw [c5]; ring

/-- **`x6` directly over `x4` along `N3` is the adjacent S2 pair `64`** (mirror of `s2adj52_of_N3`). -/
theorem s2adj64_of_N3 (F : S0xFac 9 s0x_S24 x) {h : ℝ} (hh : x 6 - x 4 = h • F.N 3) :
    Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) := by
  obtain ⟨c3, c4, c5⟩ := type24_quad_coplanar F
  have e : quad (x 6) (x 4) (x 5) (x 2) 0 - quad (x 6) (x 4) (x 5) (x 2) (0 + 1) = h • F.N 3 := by
    have q0 : quad (x 6) (x 4) (x 5) (x 2) 0 = x 6 := rfl
    have q1 : quad (x 6) (x 4) (x 5) (x 2) (0 + 1) = x 4 := rfl
    rw [q0, q1, hh]
  refine ⟨0, ?_, ?_⟩ <;> rw [e, real_inner_smul_left]
  · have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_right, c3, c4]; ring
  · rw [c4]; ring

/-- **The `J0d` residue without the special-position hypothesis**: `spa5d_resJ0dF`, with `x2` over `x5` along `N3`
sent to the adjacent pair `52` (`s2adj52_of_N3`). -/
theorem spa5d_resJ0dF' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0dF F t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 5 * oblX2 x 3 - oblX0 x 3 * oblX2 x 5 < 0)
    (b4 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) ∨ Gen.LexAny F := by
  by_cases hv : ∀ h : ℝ, x 2 - x 5 ≠ h • F.N 3
  · exact spa5d_resJ0dF hF hv hdec hs h4 h5 hω b1 b4
  · push Not at hv
    obtain ⟨h, hh⟩ := hv
    exact Or.inl (s2adj52_of_N3 F hh)

end Minimality.T24.OSpec
