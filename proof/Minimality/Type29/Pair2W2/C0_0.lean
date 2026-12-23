module

public import Minimality.Type29.Pair2Lex2Masks
public import Minimality.Type29.PairFast

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Minimality.PL29

theorem pair2_w2_h0_0 :
    SVC.allCliquesF pair2_T2 [] (List.finRange 7) (fun B =>
      if B.head? == some 0 && decide (2 ≤ B.length) then
        SVC.allWeakOrdersF pair2_T2 6 ((List.finRange 7).filter fun x => !B.contains x) (fun W =>
          (let exts := SVC.linExts (B :: W);
          pair2_rMs2.any (fun rM => exts.all fun L => Nat.testBit rM (SVC.lehmerAux L)) ||
            exts.all fun L => Nat.testBit pair2_m22 (SVC.lehmerAux L)))
      else true) = true := by
  exact of_fast0 pair2_T2 pair2_rMs2 pair2_m22 0 (by decide +kernel)

end Minimality.PL29
