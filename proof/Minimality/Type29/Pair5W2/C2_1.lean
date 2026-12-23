module

public import Minimality.Type29.Pair5Lex2Masks
public import Minimality.Type29.PairFast

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Minimality.PL29

theorem pair5_w2_h2_1 :
    SVC.allWeakOrdersF pair5_T2 6 ((List.finRange 7).filter fun x => x != 1) (fun W =>
      if (W.head?.bind List.head?).any (fun b => decide (7 / 2 ≤ b.val)) then
        (let exts := SVC.linExts ([1] :: W);
          pair5_rMs2.any (fun rM => exts.all fun L => Nat.testBit rM (SVC.lehmerAux L)) ||
            exts.all fun L => Nat.testBit pair5_m22 (SVC.lehmerAux L))
      else true) = true := by
  exact of_fast2 pair5_T2 pair5_rMs2 pair5_m22 1 (by decide +kernel)

end Minimality.PL29
