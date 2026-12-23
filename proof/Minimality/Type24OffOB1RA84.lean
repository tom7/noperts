module

public import MathlibSubset
public import Minimality.Type24OffOB1GLc
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type 24 off-`OB1`: the K0 view on the `64` / `52` right-angle ties (job RA84-LEAN)

nopert229 notes/SPINEA5-SPEC.md, section RA84.  On the right-angle `52` tie with `c = ⟪x4 - x0, x5 - x0⟫ = 0` the
right angle forces `t = 1`; facet `025` puts `6` below `2` at level 1, and the rim `2 5 3 4 6` is unimodal for `s < 1`:
`ra84_k0_52` gives `K0ViewOK F`.  Its mirror `ra84_k0sym` gives `K0ViewOK (sym24 F)` on `J64RA64w`, `c = 0`, `t < 1`.
Both K0 views are negated conjuncts of the residue, so this cuts the J64IL right-angle piece at `c = 0`, `t < 1`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec
open Minimality.LexCell

variable {x : Fin 7 → ℝ³}

/-- **RA84, `52` frame**: the K0 view on the right-angle `52` tie with `c = ⟪e4, e5⟫ = 0` (then `t = 1`, `s < 1`). -/
theorem ra84_k0_52 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0)
    (h5 : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hra : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ = 0) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ha4 : 1 < oblX0 x 4) : K0ViewOK F := by
  have hc' : ⟪x 5 - x 0, x 4 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hc
  have e4n : x 4 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have e5n : x 5 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have wn : x 2 - x 5 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hE : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr e4n
  have hF5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr e5n
  have hwe4 : ⟪x 4 - x 0, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hwe5 : ⟪x 5 - x 0, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact h4
  -- t = 1
  have ht : t = 1 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = -(s * ⟪x 5 - x 0, x 4 - x 0⟫ + (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫) := by
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec,
        inner_neg_left, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [hc'] at this
    have h0 : (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hF5.ne'
  subst ht
  -- the position of x 6 relative to e4 : p > 0
  obtain ⟨p, q, r, hy⟩ := glc_orth3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 5) (x 6 - x 0) e4n e5n wn hc hwe4 hwe5
  have n5 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub 2 5 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have nw : ⟪F.N 2, x 2 - x 5⟫ = 0 := by
    rw [F.inner_sub 2 2 5, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have n4 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 2 4 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have n6 : ⟪F.N 2, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub 2 6 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hp : 0 < p := by
    have e : ⟪F.N 2, x 6 - x 0⟫ = p * ⟪F.N 2, x 4 - x 0⟫ := by
      rw [hy, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, n5, nw]; ring
    by_contra hn; push Not at hn
    linarith only [mul_nonneg_of_nonpos_of_nonpos hn n4.le, n6, e, hn, n4]
  have h26 : ⟪x 2 - x 6, x 0 - x 4⟫ = p * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have : x 2 - x 6 = (x 5 - x 0) + (x 2 - x 5) - (x 6 - x 0) := by abel
    rw [this, hy, show x 0 - x 4 = -(x 4 - x 0) by abel]
    simp only [inner_neg_right, inner_add_left, inner_sub_left, real_inner_smul_left, hc', hwe4,
      real_inner_comm (x 4 - x 0) (x 2 - x 5)]
    ring
  have hsE : ⟪x 5 - x 3, x 0 - x 4⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec, show x 0 - x 4 = -(x 4 - x 0) by abel]
    simp only [inner_neg_right, inner_add_left, inner_sub_left, real_inner_smul_left, hc']
    ring
  have h34 : ⟪x 3 - x 4, x 0 - x 4⟫ = (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, show x 0 - x 4 = -(x 4 - x 0) by abel]
    simp only [inner_neg_right, inner_add_left, inner_sub_left, real_inner_smul_left, hc']
    ring
  have e := bs_f7 F hdec
  refine ⟨k0_up5 F ha4, ?_, Or.inl ⟨k0_dn6 F hs0 le_rfl hdec, ?_⟩⟩
  · left
    have q5 := F.neg 7 5 (by decide)
    have : 0 < s * (-⟪F.N 7, x 0 - x 4⟫) := by rw [e]; linarith only [q5]
    by_contra hc2; push Not at hc2; nlinarith only [e, q5, hs0, hc2]
  · refine robUniLex_five_k0R _ ?_ ?_ (Or.inr (Or.inl ?_))
    · left
      show 0 < ⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫
      rw [← inner_sub_left, hsE]; positivity
    · left
      show 0 < ⟪x 3, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫
      rw [← inner_sub_left, h34]; nlinarith only [hs1, hE]
    · left
      show 0 < ⟪x 2, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫
      rw [← inner_sub_left, h26]; positivity

/-- **RA84**: the K0 view of `π24 x` on the right-angle `64` tie with `c = ⟪e4, e5⟫ = 0` (then `s = 1`) and
`t < 1`. -/
theorem ra84_k0sym (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) (hc : ⟪x 4 - x 0, x 5 - x 0⟫ = 0)
    {s t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ha5 : 1 < oblX0 x 5) :
    K0ViewOK (Sym.sym24 F) := by
  obtain ⟨h4, h5, hra⟩ := hRA
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  refine ra84_k0_52 (Sym.sym24 F) (x := x ∘ Sym.pi24) (s := t) (t := s) ?_ ?_ ?_ ?_ ht0 ht1 ?_
    (by rw [o4]; exact ha5)
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_5, Sym.pi24_2]; exact h4
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5, Sym.pi24_2]; exact h5
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_5]; exact hra
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5]; rw [real_inner_comm]; exact hc
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel

end Minimality.T24.OSpec
