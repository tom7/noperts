module

public import Minimality.SATTree
public import Minimality.Type16SAT.TriDataY

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

/-! Balanced search trees of the route tables (generated from the route files), proved equal to the list lookups. -/

namespace Minimality.H16.SAT
open Minimality.H29.SAT Minimality.SATTree

/-- Tree of `triRoutesY`. -/
def triTreeY : KT Rt :=
  (.node (.node (.node (.node (.node .leaf 27 Rt.zc (.node .leaf 35 (Rt.at (V.br 0 1 2 6) (-1)) .leaf)) 94 (Rt.b4 1 1 5 6 0 1) (.node (.node .leaf 139 (Rt.b4 0 0 2 5 1 (-1)) .leaf) 142 (Rt.at (V.lv 0 1 2 3 5) 1) (.node .leaf 160 (Rt.at (V.lv 0 1 3 2 5) 1) .leaf))) 310 (Rt.at (V.mv 0 14 16) 1) (.node (.node .leaf 584 (Rt.at (V.lv 0 1 2 3 6) 1) (.node .leaf 596 (Rt.at (V.lv 1 3 4 0 2) 1) .leaf)) 624 (Rt.at (V.lv 1 3 4 0 2) 1) (.node (.node .leaf 691 (Rt.fac 0 1 11 19 2) .leaf) 818 (Rt.fac 1 17 20 1 0) (.node .leaf 976 (Rt.fac 0 2 4 10 2) .leaf)))) 1021 (Rt.fac 0 2 13 6 1) (.node (.node (.node .leaf 1083 (Rt.at (V.mv 2 9 12) 1) (.node .leaf 1196 (Rt.at (V.lv 2 5 6 0 3) 1) .leaf)) 1259 (Rt.fac 1 17 20 2 0) (.node (.node .leaf 1418 (Rt.fac 0 4 11 3 0) .leaf) 1460 (Rt.at (V.lv 1 2 3 0 4) 1) (.node .leaf 1481 (Rt.at (V.lv 1 2 3 0 4) 1) .leaf))) 1483 (Rt.at (V.mv 3 7 13) 1) (.node (.node .leaf 1527 (Rt.at (V.lv 0 3 4 1 5) (-1)) (.node .leaf 1877 (Rt.at (V.lv 0 5 6 1 4) 1) .leaf)) 1888 (Rt.fac 4 5 19 4 0) (.node (.node .leaf 1951 (Rt.fac 6 8 19 4 0) .leaf) 1972 (Rt.at (V.lv 0 1 5 4 6) 1) (.node .leaf 1993 (Rt.fac 6 10 19 4 0) .leaf))))) 2007 (Rt.fac 0 4 11 12 2) (.node (.node (.node (.node .leaf 2013 (Rt.fac 0 4 11 18 2) (.node .leaf 2095 (Rt.fac 0 4 16 15 1) .leaf)) 2097 (Rt.b4 0 0 3 5 4 1) (.node (.node .leaf 2161 (Rt.b4 4 0 4 6 5 1) .leaf) 2183 (Rt.b4 4 0 4 6 5 1) (.node .leaf 2344 (Rt.at (V.lv 1 2 5 0 6) 1) .leaf))) 2428 (Rt.at (V.lv 0 1 6 2 5) 1) (.node (.node .leaf 2829 (Rt.at (V.br 1 2 3 4) (-1)) (.node .leaf 2831 (Rt.at (V.lv 1 2 4 3 6) 1) .leaf)) 2977 (Rt.at (V.lv 3 4 5 1 2) 1) (.node (.node .leaf 2979 (Rt.at (V.lv 3 4 5 1 2) 1) .leaf) 3374 (Rt.at (V.lv 2 5 6 1 3) 1) (.node .leaf 3376 (Rt.fac 0 13 16 7 0) .leaf)))) 3378 (Rt.fac 7 13 18 7 0) (.node (.node (.node .leaf 3398 (Rt.fac 1 7 17 14 1) (.node .leaf 3462 (Rt.fac 1 7 17 18 2) .leaf)) 3485 (Rt.fac 1 7 20 18 1) (.node (.node .leaf 4213 (Rt.fac 0 11 13 9 0) .leaf) 4236 (Rt.at (V.lv 2 3 4 1 5) 1) (.node .leaf 4346 (Rt.zq 1) .leaf))) 4388 (Rt.fac 1 9 20 19 1) (.node (.node .leaf 4657 (Rt.fac 0 11 16 10 0) (.node .leaf 4661 (Rt.fac 1 10 20 11 1) .leaf)) 5165 (Rt.b4 0 2 3 5 6 (-1)) (.node (.node .leaf 5206 (Rt.fac 0 11 16 19 2) .leaf) 5647 (Rt.at (V.lv 2 4 6 3 5) (-1)) (.node .leaf 5711 (Rt.b4 7 2 4 5 6 (-1)) .leaf))))))

theorem triTreeY_find (a b c : Nat) :
    fastFind triTreeY a b c = (triRoutesY.find? fun r => r.1 == (a, b, c)).map Prod.snd :=
  fastFind_eq _ _ rfl (by decide +kernel) (by decide +kernel) a b c

end Minimality.H16.SAT
