module

public import MathlibSubset
public import Minimality.Type24OffOB1K0PR
public import Minimality.Type24OffOB1SpineA5q
public import Minimality.Type24OffOB1X2T10

/-!
# Type24OffOB1J0RAS1

J0 right-angle tie, chord 64 (J64RA64w), s = 1 off the 5-valley: the edge view 4:306:+-+ (cycle 2,5,3,4,6) closes (nopert229 notes/RISK-OFFOB1-1201.md J0 RA LEAVES SPEC; 1824 sampled residue points, one sign class).  At s = 1, x3 - x4 = t e5; the one non-forced rim fact is the not-valley hypothesis hnv.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

open Minimality.T24.ViewGen

def j0s1Rim : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

private theorem j0s1_e {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) :
    x 3 - x 4 = t • (x 5 - x 0) := by
  have h : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  rw [h, hd, hs]; simp only [one_smul]; abel

private theorem j0s1_fac (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (k : Fin 9) :
    ⟪F.N k, x 3 - x 4⟫ = t * (F.f k (x 5) - F.f k (x 0)) := by
  rw [j0s1_e hd hs, real_inner_smul_right, F.inner_sub]

private theorem j0s1_z (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (v : Fin 7) (hv : F.f 4 (x v) < 0) : ⟪x 4, x 3 - x 4⟫ < ⟪x v, x 3 - x 4⟫ := by
  have e := vm_expand F hc hRA hd 4 v
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have h3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have hB := (vm_ABC_pos F).2.1
  have hr := pr_pos (⟪x v - x 4, x 3 - x 4⟫ / vmB x) _ _ hv h3 (by linarith)
  have := pr_div_pos hB hr
  rw [inner_sub_left] at this
  linarith

private theorem j0s1_z0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    : ⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by
  have e := vm_expand F hc hRA hd 4 6
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have hB := (vm_ABC_pos F).2.1
  have h3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have : ⟪x 6 - x 4, x 3 - x 4⟫ / vmB x = 0 := by
    have : (⟪x 6 - x 4, x 3 - x 4⟫ / vmB x) * F.f 4 (x 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h h3.ne
  have := (div_eq_zero_iff.1 this).resolve_right hB.ne'
  rw [inner_sub_left] at this
  linarith

theorem j0ra_s1_nov (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (ht : 0 < t)
    (h5 : 1 < oblX0 x 5)
    (hnv : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) : Gen.LexAny F
  := by
  obtain ⟨hr1, hr2, hr3⟩ := hRA
  have hc : K0Ch64 x := ⟨hr1, hr2⟩
  have fz := fun k => j0s1_fac F hd hs k
  have f5 : F.f 5 (x 5) - F.f 5 (x 0) = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [x10_f5 F]; ring
  have a50 := F.neg 5 0 (by decide)
  have hrf : RimFacts F ![Lev.pair 3 4, Lev.pair 4 0, Lev.pair 6 4] ![0, 0, 0]
      [[(4,2,0,.neg)],[(4,3,0,.neg)],[(4,5,0,.neg)],[(6,2,0,.neg)],[(6,3,0,.neg)],[(6,5,0,.neg)],
       [(6,4,0,.zero)],[(6,4,1,.zero)],[(6,4,2,.pos)],[(2,5,0,.neg),(3,5,0,.neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    have z6 := j0s1_z0 F hc hr3 hd
    have z2 := j0s1_z F hc hr3 hd 2 (F.neg 4 2 (by decide))
    have z3 := j0s1_z F hc hr3 hd 3 (F.neg 4 3 (by decide))
    have z5 := j0s1_z F hc hr3 hd 5 (F.neg 4 5 (by decide))
    have hC := (vm_ABC_pos F).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact z2
    · exact z3
    · exact z5
    · show ⟪x 6, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫; linarith
    · show ⟪x 6, x 3 - x 4⟫ < ⟪x 3, x 3 - x 4⟫; linarith
    · show ⟪x 6, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫; linarith
    · exact z6
    · show ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫
      have := hr1; rw [inner_sub_left] at this; linarith
    · show ⟪x 4, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫
      have : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := hC
      rw [inner_sub_left] at this; linarith
    · have e : ∀ v : Fin 7, ⟪x v, x 3 - x 4⟫ = t * ⟪x v, x 5 - x 0⟫ := fun v => by
        rw [j0s1_e hd hs, real_inner_smul_right]
      rcases hnv with h | h
      · left; show ⟪x 2, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫
        rw [e, e]; nlinarith
      · right; show ⟪x 3, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫
        rw [e, e]; nlinarith
  have hff : FacFacts F ![Lev.pair 3 4, Lev.pair 4 0, Lev.pair 6 4] ![0, 0, 0]
      [(0,0,.neg),(1,0,.neg),(2,0,.zero),(4,0,.neg),(5,0,.neg),(6,0,.pos),(7,0,.pos)] := by
    unfold FacFacts AllP
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ⟪F.N 0, x 3 - x 4⟫ < 0
      rw [fz]; nlinarith [F.neg 0 5 (by decide), F.zero 0 0 (by decide)]
    · show ⟪F.N 1, x 3 - x 4⟫ < 0
      rw [fz]; nlinarith [F.neg 1 5 (by decide), F.zero 1 0 (by decide)]
    · show ⟪F.N 2, x 3 - x 4⟫ = 0
      rw [fz, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    · show ⟪F.N 4, x 3 - x 4⟫ < 0
      rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 3 (by decide)]
    · show ⟪F.N 5, x 3 - x 4⟫ < 0
      rw [fz, f5]; nlinarith [mul_pos (sub_pos.2 h5) (neg_pos.2 a50), mul_pos ht (mul_pos (sub_pos.2 h5) (neg_pos.2 a50))]
    · show 0 < ⟪F.N 6, x 3 - x 4⟫
      rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith [F.neg 6 4 (by decide)]
    · show 0 < ⟪F.N 7, x 3 - x 4⟫
      rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have hlf : LexFacFacts F ![Lev.pair 3 4, Lev.pair 4 0, Lev.pair 6 4] ![0, 0, 0] [] := by
    unfold LexFacFacts AllP; trivial
  have hlr : LexRimFacts F ![Lev.pair 3 4, Lev.pair 4 0, Lev.pair 6 4] ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP; trivial
  exact lexAny_of_view F ![Lev.pair 3 4, Lev.pair 4 0, Lev.pair 6 4] ![0, 0, 0] j0s1Rim
    ({6,7,8} : Finset (Fin 9)) ({0,1,2,3,4,5} : Finset (Fin 9))
    [(0,0,.neg),(1,0,.neg),(2,0,.zero),(4,0,.neg),(5,0,.neg),(6,0,.pos),(7,0,.pos)] hff
    [[(4,2,0,.neg)],[(4,3,0,.neg)],[(4,5,0,.neg)],[(6,2,0,.neg)],[(6,3,0,.neg)],[(6,5,0,.neg)],
     [(6,4,0,.zero)],[(6,4,1,.zero)],[(6,4,2,.pos)],[(2,5,0,.neg),(3,5,0,.neg)]] hrf
    [] hlf [] hlr (by decide)

end Minimality.T24.OSpec
