module

public import MathlibSubset
public import Minimality.Type24OffOB1J0RegI
public import Minimality.Type24OffOB1Res41

/-!
# Type24OffOB1Res42

Open statement All42: OpenSpecialAll41 with J0 regime I closed on both chords (piece A by j0I_close_res, the mirrored piece C by j0I_close on Sym.sym24 F with tilt_mirror).  Remaining off-OB1 pieces: J0b and J0d (regime IV rest J0IVRest41), K0RestRA7 (regimes G1, R4).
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

theorem j0resA_close42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0aF F s) (r : J0ResA41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  exact j0I_close_res F r.1 hd hs ht hst h4 h5 (hcor_of_nw hNW h4 h5) p r.2

theorem j0resC_close42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0cF F t) (r : J0ResC41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F r.1 hd h4 h5 b2
  have hK : 0 < kOm x := p.1.1.1.1.1
  have ht1 : t ≤ 1 := p.1.1.1.1.2.1
  have hK' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
  have hnH : ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ <
      max ⟪(x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫
        ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ := by
    have := p.1.1.1.1.2.2.1
    simp only [Function.comp_apply]
    rw [max_comm]
    exact this
  exact Sym.lexAny_sym F (j0I_close (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4
    (hcor_of_nw (comb_noWall_sym hNW) m3 m4) hK' ht1 hnH (tilt_mirror F p.1.1.2) r.2)

end Minimality.T24.OSpec
