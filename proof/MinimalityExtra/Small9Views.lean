module

public import MinimalityExtra.Small9Views1
public import MinimalityExtra.Small9Views2
public import MinimalityExtra.Small9Views3

/-! The certificates cover all views `u` with `u₃ ≥ 0`. -/

@[expose] public section

namespace MinimalityExtra.Small9
open NearCover

theorem root0 : Good dat [(1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-6955, 7517, 280) (good_split (-3656, 8122, -1515) (good_split (-1886, 7, 149) (good_split (-844, 4599, -2563) (good_split (-118, -169, 207) c0 (good_split (736, -729, 3294) c1 c2)) (good_split (-23548723134, -5614381017, 3128866829) c3 c4)) (good_split (-844, 4599, -2563) (good_split (-118, -169, 207) c5 (good_split (736, -729, 3294) (good_split (4302, 3017, -4017) c6 c7) c8)) c9)) c10) (good_split (-3656, 8122, -1515) (good_split (-844, 4599, -2563) c11 c12) (good_split (-1886, 7, 149) c13 (good_split (-844, 4599, -2563) c14 (good_split (-118, -169, 207) (good_split (3824, -4800, -5857) c15 (good_split (4302, 3017, -4017) c16 (good_split (5183, -834, -4689) c17 (good_split (-36632894602, -23382427289, 33141354966) (good_split (-285065, -310187, 257895) (good_split (-103730, 102028, 8195) c18 c19) c20) c21)))) c22)))))

theorem root1 : Good dat [(1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-6955, 7517, 280) c23 (good_split (-4426, -7693, -3971) (good_split (-1886, 7, 149) (good_split (-1448, -6327, -5345) c24 c25) (good_split (-1448, -6327, -5345) (good_split (-118, -169, 207) (good_split (3582, 3422, 1023) (good_split (4302, 3017, -4017) c26 c27) (good_split (3824, -4800, -5857) (good_split (4069, 277, 4039) (good_split (4302, 3017, -4017) c28 c29) c30) c31)) c32) (good_split (3582, 3422, 1023) c33 c34))) (good_split (-1886, 7, 149) c35 (good_split (-1448, -6327, -5345) c36 (good_split (-118, -169, 207) (good_split (3582, 3422, 1023) (good_split (3824, -4800, -5857) c37 (good_split (4302, 3017, -4017) c38 (good_split (5183, -834, -4689) c39 (good_split (-248266634, 419016204, 441778007) (good_split (119885914, 457098516, 164472053) c40 c41) c42)))) c43) c44)))))

theorem root2 : Good dat [(-1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-4426, -7693, -3971) (good_split (-1448, -6327, -5345) (good_split (736, -729, 3294) c45 c46) (good_split (-844, 4599, -2563) c47 c48)) (good_split (-3656, 8122, -1515) (good_split (-844, 4599, -2563) (good_split (-118, -169, 207) (good_split (736, -729, 3294) (good_split (3582, 3422, 1023) (good_split (4069, 277, 4039) c49 c50) c51) c52) (good_split (736, -729, 3294) (good_split (4069, 277, 4039) (good_split (4302, 3017, -4017) c53 c54) c55) (good_split (3582, 3422, 1023) (good_split (4069, 277, 4039) c56 c57) c58))) (good_split (3582, 3422, 1023) (good_split (175865, -110376, 61512) c59 c60) c61)) c62))

theorem root3 : Good dat [(-1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-6955, 7517, 280) (good_split (-4426, -7693, -3971) (good_split (-3656, 8122, -1515) (good_split (-1448, -6327, -5345) (good_split (-844, 4599, -2563) c63 (good_split (736, -729, 3294) (good_split (4537, -1085, 7169) c64 (good_split (257161881, 828277809, 929568916) c65 (good_split (-1271792425980, -14736533554278, -10854072550073) c66 c67))) c68)) (good_split (-844, 4599, -2563) c69 c70)) (good_split (-1448, -6327, -5345) (good_split (736, -729, 3294) (good_split (3824, -4800, -5857) c71 (good_split (4069, 277, 4039) c72 (good_split (4537, -1085, 7169) (good_split (32797629513779, 642379812582929, 434180107694627) c73 c74) c75))) c76) c77)) c78) (good_split (-4426, -7693, -3971) (good_split (-1886, 7, 149) (good_split (-1448, -6327, -5345) (good_split (736, -729, 3294) (good_split (3824, -4800, -5857) (good_split (4069, 277, 4039) c79 (good_split (4537, -1085, 7169) c80 c81)) c82) c83) c84) c85) c86))

theorem perm {a b : V3} (h : Good dat [a, b, (0, 0, 1)]) : Good dat [b, a, (0, 0, 1)] :=
  fun u hu hg => h u hu (by simpa [and_left_comm] using hg)

theorem good : Good dat [(0, 0, 1)] :=
  good_split (1, 0, 0) (good_split (0, 1, 0) (perm root0) (perm root1)) (good_split (0, 1, 0) (perm root2) (perm root3))

end MinimalityExtra.Small9
