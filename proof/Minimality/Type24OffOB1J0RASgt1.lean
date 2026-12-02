module

public import Minimality.Type24OffOB1J0RAS1
public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1J0RASgt1

J0 right-angle pieces, s > 1 off the valley (Carbon A127 item 1, exact-checked in nopert229 notes/RISK-OFFOB1-1201.md A127 CHECK): j0ra_sgt1_nv_ppp (view 5:023:+++) and j0ra_sgt1_nv_pmp_w (view 5:023:+-+, WEAKENED: excludes the boundary ties z0 = z2 with hE3 = 0 and z0 = z2 = z3, where the hand computation shows this view is not unimodal; those ties stay open).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Rim of the 5:023 views: the cycle 0, 2, 3, 5. -/
def j0sRim : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
/-- Rim 0, 2, 3, 4. -/
def j0sRim5 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
/-- Rim 0, 2, 3, 4. -/
def j0sRim4 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

/-- Facet 8 is up at level 0 for the view x0 - x5 when s > 1. -/
theorem j0s_n8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t) :
    0 < ⟪F.N 8, x 0 - x 5⟫ := by
  have hdN : ⟪F.N 8, x 3 - x 0⟫ = s * ⟪F.N 8, x 4 - x 0⟫ + t * ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h3 := F.inner_sub 8 3 0
  have h4 := F.inner_sub 8 4 0
  have hz3 := F.zero 8 3 (by decide)
  have hz4 := F.zero 8 4 (by decide)
  have hn0 := F.neg 8 0 (by decide)
  have hx : ⟪F.N 8, x 0 - x 5⟫ = -⟪F.N 8, x 5 - x 0⟫ := by
    rw [← inner_neg_right]; congr 1; abel
  have key : t * ⟪F.N 8, x 5 - x 0⟫ = (1 - s) * ⟪F.N 8, x 4 - x 0⟫ := by
    linear_combination (-1 : ℝ) * hdN + h3 - h4 + hz3 - hz4
  have ha : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [h4]; linarith
  have hp : 0 < t * ⟪F.N 8, x 0 - x 5⟫ := by
    have e : t * ⟪F.N 8, x 0 - x 5⟫ = (s - 1) * ⟪F.N 8, x 4 - x 0⟫ := by
      rw [hx]; linear_combination (-1 : ℝ) * key
    rw [e]; exact mul_pos (by linarith) ha
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg ht.le (neg_nonneg.2 hc)]


/-- `0 - 5` direction in the orthogonal frame at `x4`. -/
theorem j0s_e {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 0 - x 5) = (-(s - 1)) • (x 0 - x 4) - (x 3 - x 4) := by
  have h5 : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by rw [hd]; abel
  have h1 : t • (x 0 - x 5) = -(t • (x 5 - x 0)) := by
    rw [← smul_neg]; congr 1; abel
  rw [h1, h5]
  module

theorem j0s_inner_e {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (y : ℝ³) :
    t * ⟪y, x 0 - x 5⟫ = -(s - 1) * ⟪y, x 0 - x 4⟫ - ⟪y, x 3 - x 4⟫ := by
  have := congrArg (fun w => ⟪y, w⟫) (j0s_e hd)
  simp only [real_inner_smul_right, inner_sub_right] at this ⊢
  exact this

/-- Depths: `z4` exceeds `z0`, `z2`, `z3` along `x0 - x5`, and `z6 = z4`. -/
theorem j0s_z (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t) :
    ⟪x 0, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ ∧ ⟪x 2, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ ∧
    ⟪x 3, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ ∧ ⟪x 6, x 0 - x 5⟫ = ⟪x 4, x 0 - x 5⟫ := by
  obtain ⟨hr1, hr2, hr3⟩ := hRA
  have hc : K0Ch64 x := ⟨hr1, hr2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hr3
  have hAB : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hr3
  have key : ∀ v, t * (⟪x v, x 0 - x 5⟫ - ⟪x 4, x 0 - x 5⟫) =
      -(s - 1) * ⟪x v - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫ := by
    intro v
    have := j0s_inner_e hd (x v - x 4)
    rw [inner_sub_left, inner_sub_left, inner_sub_left] at this
    rw [mul_sub, inner_sub_left, inner_sub_left]; linarith
  have hs1 : 0 < s - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 0
    have h0 : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
    rw [hAB, h0] at this
    have : t * (⟪x 0, x 0 - x 5⟫ - ⟪x 4, x 0 - x 5⟫) < 0 := by rw [this]; nlinarith
    nlinarith
  · have e8 := vm_expand F hc hr3 hd 8 2
    have e4 := vm_expand F hc hr3 hd 4 2
    rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e8
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have n82 := F.neg 8 2 (by decide)
    have n80 := F.neg 8 0 (by decide)
    have n42 := F.neg 4 2 (by decide)
    have n43 := F.neg 4 3 (by decide)
    have hp : 0 < ⟪x 2 - x 4, x 0 - x 4⟫ := by
      by_contra hn
      have : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hA.le
      nlinarith
    have hq : 0 < ⟪x 2 - x 4, x 3 - x 4⟫ := by
      by_contra hn
      have : ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hB.le
      nlinarith
    have := key 2
    have : t * (⟪x 2, x 0 - x 5⟫ - ⟪x 4, x 0 - x 5⟫) < 0 := by rw [this]; nlinarith
    nlinarith
  · have := key 3
    have h3 : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
    rw [hBA, h3] at this
    have : t * (⟪x 3, x 0 - x 5⟫ - ⟪x 4, x 0 - x 5⟫) < 0 := by rw [this]; nlinarith
    nlinarith
  · have := key 6
    rw [hCA, hCB] at this
    have h0 : t * (⟪x 6, x 0 - x 5⟫ - ⟪x 4, x 0 - x 5⟫) = 0 := by rw [this]; ring
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith

/-- `j0ra_sgt1_nv_ppp`: view `5:023:+++`, rim `0 2 3 4`. -/
theorem j0ra_sgt1_nv_ppp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 1 ≤ t)
    (h4 : 1 < oblX0 x 4) (h5 : 1 < oblX0 x 5)
    (hE3 : ⟪F.N 7, x 5 - x 0⟫ ≤ 0)
    (hR29a : ⟪x 5, -F.N 4⟫ ≤ ⟪x 3, -F.N 4⟫ ∧ ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫)
    (hnv : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (hz : ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫) : Gen.LexAny F := by
  have f5 : 0 < ⟪F.N 5, x 0 - x 5⟫ := x10_n5 F h5
  have f8 : 0 < ⟪F.N 8, x 0 - x 5⟫ := j0s_n8 F hd hs (by linarith)
  obtain ⟨z0, z2, z3, -⟩ := j0s_z F hRA hd hs (by linarith)
  have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [[(4,0,0,.pos)],[(4,2,0,.pos)],[(4,3,0,.pos)],[(2,0,0,.neg),(2,3,0,.neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨z0, z2, z3, hz⟩
  have hlf : LexFacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexFacFacts AllP; trivial
  have hlr : LexRimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP; trivial
  rcases lt_or_eq_of_le hE3 with h7 | h7
  · have f7 : 0 < ⟪F.N 7, x 0 - x 5⟫ := by
      have e : ⟪F.N 7, x 0 - x 5⟫ = -⟪F.N 7, x 5 - x 0⟫ := by
        rw [← inner_neg_right]; congr 1; abel
      rw [e]; linarith
    have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .pos), (8, 0, .pos)] := by
      unfold FacFacts AllP
      exact ⟨f5, f7, f8⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] j0sRim4
      ({0, 1, 4, 5, 7, 8} : Finset (Fin 9)) ({2, 3, 6} : Finset (Fin 9))
      [(5, 0, .pos), (7, 0, .pos), (8, 0, .pos)] hff
      [[(4,0,0,.pos)],[(4,2,0,.pos)],[(4,3,0,.pos)],[(2,0,0,.neg),(2,3,0,.neg)]] hrf
      [] hlf [] hlr (by decide)
  · have f7 : ⟪F.N 7, x 0 - x 5⟫ = 0 := by
      have e : ⟪F.N 7, x 0 - x 5⟫ = -⟪F.N 7, x 5 - x 0⟫ := by
        rw [← inner_neg_right]; congr 1; abel
      rw [e, h7]; simp
    have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .zero), (8, 0, .pos)] := by
      unfold FacFacts AllP
      exact ⟨f5, f7, f8⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] j0sRim4
      ({0, 1, 4, 5, 7, 8} : Finset (Fin 9)) ({2, 3, 6} : Finset (Fin 9))
      [(5, 0, .pos), (7, 0, .zero), (8, 0, .pos)] hff
      [[(4,0,0,.pos)],[(4,2,0,.pos)],[(4,3,0,.pos)],[(2,0,0,.neg),(2,3,0,.neg)]] hrf
      [] hlf [] hlr (by decide)


/-- Weakened `j0ra_sgt1_nv_pmp` (hz dropped, ht weakened to 0 < t, hx added): view `5:023:+-+` = lex(x0-x5, x5-x2, x3-x5).  Extra hypothesis `hx`
excludes exactly the boundary points `z0 = z2` with (`<N7,e5> = 0` or `z3 = z2`). -/
theorem j0ra_sgt1_nv_pmp_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h5 : 1 < oblX0 x 5)
    (hE3 : ⟪F.N 7, x 5 - x 0⟫ ≤ 0)
    (hx : ⟪x 0, x 0 - x 5⟫ < ⟪x 2, x 0 - x 5⟫ ∨
      (⟪F.N 7, x 5 - x 0⟫ < 0 ∧ ⟪x 3, x 0 - x 5⟫ < ⟪x 2, x 0 - x 5⟫)) : Gen.LexAny F := by
  have f5 : 0 < ⟪F.N 5, x 0 - x 5⟫ := x10_n5 F h5
  have f8 : 0 < ⟪F.N 8, x 0 - x 5⟫ := j0s_n8 F hd hs (by linarith)
  obtain ⟨z0, z2, z3, z6⟩ := j0s_z F hRA hd hs (by linarith)
  have hlf : LexFacFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexFacFacts AllP; trivial
  have hlr : LexRimFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP; trivial
  have e7 : ⟪F.N 7, x 0 - x 5⟫ = -⟪F.N 7, x 5 - x 0⟫ := by
    rw [← inner_neg_right]; congr 1; abel
  rcases lt_or_eq_of_le hE3 with h7 | h7
  · have f7 : 0 < ⟪F.N 7, x 0 - x 5⟫ := by rw [e7]; linarith
    have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .pos), (8, 0, .pos)] := by
      unfold FacFacts AllP
      exact ⟨f5, f7, f8⟩
    have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0]
        [[(0,2,0,.neg),(3,2,0,.neg)]] := by
      unfold RimFacts CnfP AllP AnyP
      rcases hx with h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0] j0sRim
      ({0, 1, 3, 4, 5, 7, 8} : Finset (Fin 9)) ({2, 6} : Finset (Fin 9))
      [(5, 0, .pos), (7, 0, .pos), (8, 0, .pos)] hff
      [[(0,2,0,.neg),(3,2,0,.neg)]] hrf [] hlf [] hlr (by decide)
  · have f7 : ⟪F.N 7, x 0 - x 5⟫ = 0 := by rw [e7, h7]; simp
    have hlt : ⟪x 0, x 0 - x 5⟫ < ⟪x 2, x 0 - x 5⟫ := by
      rcases hx with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by rw [h7]; exact lt_irrefl _)
    have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .zero), (8, 0, .pos)] := by
      unfold FacFacts AllP
      exact ⟨f5, f7, f8⟩
    have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0]
        [[(6,0,0,.pos)],[(6,2,0,.pos)],[(6,3,0,.pos)],[(0,2,0,.neg)]] := by
      unfold RimFacts CnfP AllP AnyP
      refine ⟨?_, ?_, ?_, hlt⟩
      · show ⟪x 0, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
        linarith
      · show ⟪x 2, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
        linarith
      · show ⟪x 3, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
        linarith
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 5 2, Lev.pair 3 5] ![0, 0, 0] j0sRim5
      ({0, 1, 3, 4, 5, 8} : Finset (Fin 9)) ({2, 6, 7} : Finset (Fin 9))
      [(5, 0, .pos), (7, 0, .zero), (8, 0, .pos)] hff
      [[(6,0,0,.pos)],[(6,2,0,.pos)],[(6,3,0,.pos)],[(0,2,0,.neg)]] hrf [] hlf [] hlr (by decide)

end Minimality.T24.OSpec
