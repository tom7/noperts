module

public import Minimality.SATTree
public import Minimality.Type16SAT.TriDataX

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

/-! Balanced search trees of the route tables (generated from the route files), proved equal to the list lookups. -/

namespace Minimality.H16.SAT
open Minimality.H29.SAT Minimality.SATTree

/-- Tree of `triRoutesX`. -/
def triTreeX : KT Rt :=
  (.node (.node (.node (.node .leaf 81 (Rt.b4 5 1 4 5 0 1) (.node .leaf 101 (Rt.at (V.lv 0 1 5 3 6) 1) .leaf)) 121 (Rt.at (V.lv 0 1 6 3 5) 1) (.node (.node .leaf 202 (Rt.b4 0 0 2 5 1 (-1)) .leaf) 978 (Rt.fac 0 2 4 12 2) (.node .leaf 1086 (Rt.at (V.lv 0 3 4 1 5) (-1)) .leaf))) 1613 (Rt.at (V.mv 3 13 17) 1) (.node (.node (.node .leaf 1970 (Rt.fac 1 9 17 4 0) .leaf) 1994 (Rt.fac 1 10 20 4 0) (.node .leaf 2034 (Rt.fac 7 12 18 4 0) .leaf)) 2340 (Rt.at (V.lv 1 2 5 0 6) 1) (.node (.node .leaf 2407 (Rt.at (V.lv 1 2 5 0 6) 1) .leaf) 2848 Rt.zc (.node .leaf 2852 (Rt.fac 1 9 17 6 0) .leaf)))) 2870 Rt.zc (.node (.node (.node .leaf 2936 (Rt.at (V.lv 1 2 5 3 6) 1) (.node .leaf 2956 (Rt.at (V.lv 1 2 6 3 5) 1) .leaf)) 4193 (Rt.fac 1 9 10 14 2) (.node (.node .leaf 4217 (Rt.fac 1 9 17 11 1) .leaf) 4238 (Rt.fac 1 9 17 12 1) (.node .leaf 4259 (Rt.fac 1 9 17 13 1) .leaf))) 4302 (Rt.fac 5 9 18 15 1) (.node (.node (.node .leaf 4303 (Rt.at (V.lv 3 4 6 1 5) 1) .leaf) 4304 (Rt.fac 1 9 20 15 1) (.node .leaf 4344 (Rt.fac 1 9 17 18 2) .leaf)) 4345 (Rt.fac 1 9 17 19 2) (.node (.node .leaf 4703 (Rt.fac 1 10 20 13 1) .leaf) 4743 (Rt.at (V.lv 3 4 5 1 6) 1) (.node .leaf 4745 (Rt.fac 1 10 20 15 1) .leaf)))))

theorem triTreeX_find (a b c : Nat) :
    fastFind triTreeX a b c = (triRoutesX.find? fun r => r.1 == (a, b, c)).map Prod.snd :=
  fastFind_eq _ _ rfl (by decide +kernel) (by decide +kernel) a b c

end Minimality.H16.SAT
