module

public import MinimalityExtra.NineFacesNearViews1

/-! The certificates cover all views `u` with `u₃ ≥ 0`. -/

@[expose] public section

namespace MinimalityExtra.NineFacesNear
open NearCover

theorem root0 : Good dat [(1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (1943, 106, -6) (good_split (-844, 879, 2019) (good_split (1022, 1015, -1591) (good_split (-704, 1031, -1119) (good_split (1575, -1412, 109) c0 c1) c2) (good_split (-704, 1031, -1119) c3 (good_split (1575, -1412, 109) c4 c5))) c6) c7)

theorem root1 : Good dat [(1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (124, 2009, 908) (good_split (1943, 106, -6) (good_split (-844, 879, 2019) (good_split (1022, 1015, -1591) c8 (good_split (-1397, -1431, 275) (good_split (-224153476, 83504221, 44124700) c9 c10) c11)) (good_split (1022, 1015, -1591) (good_split (-15, -1543, 1175) c12 c13) c14)) c15) (good_split (1943, 106, -6) (good_split (-844, 879, 2019) c16 (good_split (1022, 1015, -1591) (good_split (-1397, -1431, 275) c17 (good_split (-2692491186, -2758020678, 4142513723) c18 c19)) c20)) (good_split (-844, 879, 2019) (good_split (6238962889, 440549592, 199113504) c21 c22) c23)))

theorem root2 : Good dat [(-1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (124, 2009, 908) (good_split (1943, 106, -6) (good_split (1022, 1015, -1591) (good_split (1863813, 0, 162556) c24 c25) (good_split (-704, 1031, -1119) c26 c27)) (good_split (1022, 1015, -1591) c28 (good_split (-704, 1031, -1119) (good_split (-1479, -273, -1440) (good_split (-15, -1543, 1175) c29 c30) (good_split (-15, -1543, 1175) c31 (good_split (-1397, -1431, 275) c32 (good_split (-400024967835, -486367694633, 185522838505) c33 (good_split (456506961148, -195281896831, 363066436023) c34 c35))))) (good_split (1575, -1412, 109) c36 (good_split (-1479, -273, -1440) c37 c38))))) c39)

theorem root3 : Good dat [(-1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (124, 2009, 908) (good_split (-704, 1031, -1119) c40 c41) (good_split (-844, 879, 2019) (good_split (-704, 1031, -1119) c42 (good_split (1575, -1412, 109) c43 c44)) c45))

theorem perm {a b : V3} (h : Good dat [a, b, (0, 0, 1)]) : Good dat [b, a, (0, 0, 1)] :=
  fun u hu hg => h u hu (by simpa [and_left_comm] using hg)

theorem good : Good dat [(0, 0, 1)] :=
  good_split (1, 0, 0) (good_split (0, 1, 0) (perm root0) (perm root1)) (good_split (0, 1, 0) (perm root2) (perm root3))

end MinimalityExtra.NineFacesNear
