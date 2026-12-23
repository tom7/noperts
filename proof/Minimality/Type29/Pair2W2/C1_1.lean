module

public import Minimality.Type29.Pair2Lex2Masks
public import Minimality.Type29.PairFast

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Minimality.PL29

theorem pair2_w2_h1_1 :
    SVC.allWeakOrdersF pair2_T2 6 ((List.finRange 7).filter fun x => x != 1) (fun W =>
      if (W.head?.bind List.head?).all (fun b => decide (b.val < 7 / 2)) then
        (let exts := SVC.linExts ([1] :: W);
          pair2_rMs2.any (fun rM => exts.all fun L => Nat.testBit rM (SVC.lehmerAux L)) ||
            exts.all fun L => Nat.testBit pair2_m22 (SVC.lehmerAux L))
      else true) = true := by
  exact of_fast1 pair2_T2 pair2_rMs2 pair2_m22 1 (by decide +kernel)

end Minimality.PL29
