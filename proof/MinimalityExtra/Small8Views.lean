module

public import MinimalityExtra.Small8Views1
public import MinimalityExtra.Small8Views2
public import MinimalityExtra.Small8Views3

/-! The certificates cover all views `u` with `u₃ ≥ 0`. -/

@[expose] public section

namespace MinimalityExtra.Small8
open NearCover

theorem root0 : Good dat [(1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-4318, -6289, 4058) (good_split (-2630, 6103, 434) (good_split (-4, 9, -2) c0 (good_split (4475, 2550, -118) (good_split (13894, -2416, -4603) c1 (good_split (-77585, -276675, 12803) c2 (good_split (2630, 1953, -434) (good_split (780852127822, -73458203859, -263519084242) c3 c4) c5))) c6)) c7) (good_split (-3865, 3192, -5423) (good_split (6073, -2317, 2624) c8 c9) (good_split (-2630, 6103, 434) (good_split (-367, -581, 448) (good_split (-4, 9, -2) c10 (good_split (13894, -2416, -4603) (good_split (41652424558, -62659720315, 6883951490) (good_split (53498, 28745, -40190) c11 c12) c13) c14)) (good_split (-4, 9, -2) (good_split (6073, -2317, 2624) (good_split (6470, -4898, -11633) c15 c16) c17) c18)) (good_split (-367, -581, 448) (good_split (-2199938958, -1197511717, 2067473898) c19 c20) c21))))

theorem root1 : Good dat [(1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-4318, -6289, 4058) (good_split (-2630, 6103, 434) c22 (good_split (-1784, -2268, -677) (good_split (360, 1549, 2947) (good_split (4475, 2550, -118) c23 c24) (good_split (475, 1257, 3776) (good_split (4475, 2550, -118) c25 (good_split (6470, -4898, -11633) c26 c27)) c28)) (good_split (360, 1549, 2947) (good_split (4475, 2550, -118) (good_split (6470, -4898, -11633) c29 c30) c31) c32))) (good_split (-367, -581, 448) (good_split (360, 1549, 2947) c33 c34) (good_split (360, 1549, 2947) c35 (good_split (475, 1257, 3776) c36 c37))))

theorem root2 : Good dat [(-1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-4318, -6289, 4058) (good_split (-3865, 3192, -5423) (good_split (-1784, -2268, -677) (good_split (-367, -581, 448) (good_split (360, 1549, 2947) (good_split (475, 1257, 3776) (good_split (24242575, 64153509, -161870528) c38 (good_split (497653225, -101397373, 3956081216) (good_split (19475, -277284, 154816) c39 c40) c41)) c42) c43) c44) c45) (good_split (-1784, -2268, -677) c46 (good_split (-4, 9, -2) (good_split (4475, 2550, -118) c47 c48) (good_split (4475, 2550, -118) c49 (good_split (6073, -2317, 2624) (good_split (-588720, -627107, -223410) c50 (good_split (7, 3, 0) c51 c52)) c53))))) (good_split (-3865, 3192, -5423) (good_split (-1784, -2268, -677) c54 (good_split (-367, -581, 448) c55 c56)) c57))

theorem root3 : Good dat [(-1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-3865, 3192, -5423) (good_split (-2630, 6103, 434) (good_split (-4, 9, -2) (good_split (360, 1549, 2947) c58 c59) c60) c61) (good_split (-2630, 6103, 434) (good_split (-1784, -2268, -677) c62 (good_split (-2554766, 3147419, 0) c63 c64)) (good_split (-1784, -2268, -677) (good_split (360, 1549, 2947) c65 (good_split (475, 1257, 3776) (good_split (6073, -2317, 2624) (good_split (6470, -4898, -11633) c66 c67) (good_split (-1251516073425, 10317691421093, 15747972425504) c68 c69)) (good_split (6073, -2317, 2624) c70 c71))) c72)))

theorem perm {a b : V3} (h : Good dat [a, b, (0, 0, 1)]) : Good dat [b, a, (0, 0, 1)] :=
  fun u hu hg => h u hu (by simpa [and_left_comm] using hg)

theorem good : Good dat [(0, 0, 1)] :=
  good_split (1, 0, 0) (good_split (0, 1, 0) (perm root0) (perm root1)) (good_split (0, 1, 0) (perm root2) (perm root3))

end MinimalityExtra.Small8
