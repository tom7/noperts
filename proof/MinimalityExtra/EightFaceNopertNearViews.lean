module

public import MinimalityExtra.EightFaceNopertNearViews1
public import MinimalityExtra.EightFaceNopertNearViews2

/-! The certificates cover all views `u` with `u₃ ≥ 0`. -/

@[expose] public section

namespace MinimalityExtra.EightFaceNopertNear
open NearCover

theorem root0 : Good dat [(1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-617, 913, -541) (good_split (-1675, -298, 610) c0 (good_split (1425, -528, 542) (good_split (-267, -131, 803) c1 c2) c3)) (good_split (409, -1547, -585) c4 (good_split (-1675, -298, 610) c5 (good_split (-267, -131, 803) c6 c7))))

theorem root1 : Good dat [(1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (1059, 1200, 795) (good_split (409, -1547, -585) (good_split (-1675, -298, 610) c8 (good_split (-267, -131, 803) c9 c10)) c11) (good_split (-1323, -555, -1746) c12 c13))

theorem root2 : Good dat [(-1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (1059, 1200, 795) (good_split (-617, 913, -541) (good_split (-1323, -555, -1746) c14 (good_split (-1675, -298, 610) (good_split (1425, -528, 542) c15 (good_split (-267, -131, 803) c16 c17)) c18)) c19) c20)

theorem root3 : Good dat [(-1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (1059, 1200, 795) c21 (good_split (-617, 913, -541) c22 (good_split (-1323, -555, -1746) c23 (good_split (409, -1547, -585) c24 (good_split (1425, -528, 542) c25 (good_split (-14180363, 28652011, -10645315) c26 (good_split (233989339124, -328798467296, 29368483989) c27 c28)))))))

theorem perm {a b : V3} (h : Good dat [a, b, (0, 0, 1)]) : Good dat [b, a, (0, 0, 1)] :=
  fun u hu hg => h u hu (by simpa [and_left_comm] using hg)

theorem good : Good dat [(0, 0, 1)] :=
  good_split (1, 0, 0) (good_split (0, 1, 0) (perm root0) (perm root1)) (good_split (0, 1, 0) (perm root2) (perm root3))

end MinimalityExtra.EightFaceNopertNear
