module

public import Minimality.LeafBE05
public import Minimality.LeafBUpper3D
public import Minimality.LeafBP11a
public import Minimality.LeafBWalls
public import Minimality.LeafBP11c
public import Minimality.LeafBP11d
public import Minimality.A76
public import Minimality.LeafBLe
public import Minimality.LeafBGt

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Final

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24

/-- leaf b directly: `A76.LeafBRestP1T` (= `LeafHyp -> False`, curried), without the A94 / A100 `RecipOK`
detour; the `¬Sig36` context fields of `UVCtx` are discharged by `A100.sig36_closed`. -/
theorem leafBRestP1T_proof
    (hU : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → E05.Upper3 x)
    (ha : Part11a_Double) (hb : Part11b_Walls) (hc : Part11c_Open) (hd : Part11d_Single) :
    A76.LeafBRestP1T := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp hτ
  have hL : A100.LeafHyp x F s t := ⟨hCR, hq, hr, hR, hP4, hP5, hJ, hJ', hs1, ht1, hA, hB, hm, hp, hτ⟩
  rcases lt_or_ge 0 (WW x) with hW | hW
  · exact E05.posW_false (pw_of_leaf hL hW) (hU x F s t (pw_of_leaf hL hW))
  rcases lt_or_ge 0 (WW (x ∘ Sym.pi24)) with hW' | hW'
  · exact E05.posW_false (pw_mirror hL hW') (hU _ _ _ _ (pw_mirror hL hW'))
  obtain ⟨hU1, hV1⟩ := part1_proof x F s t hL.1 hW hW'
  exact part11_of ha hb hc hd x F s t hL hW hW' hU1 hV1
    (fun hS => A100.sig36_closed hL hS) (fun hS => A100.sig36_closed_sym hL hS)

theorem leafBRestP1T_proof' : A76.LeafBRestP1T :=
  leafBRestP1T_proof (fun _ _ _ _ h => Upper3D.upper3_all h) P11aB.part11a_proof part11b_proof part11c_proof
    (part11d_of (fun D hu hjk => P11d.le_case D hu hjk) (fun D hu hkj => P11d.gt_case D hu hkj))

end Minimality.LeafB.Final
