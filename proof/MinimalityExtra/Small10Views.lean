module

public import MinimalityExtra.Small10Views1
public import MinimalityExtra.Small10Views2
public import MinimalityExtra.Small10Views3

/-! The certificates cover all views `u` with `u₃ ≥ 0`. -/

@[expose] public section

namespace MinimalityExtra.Small10
open NearCover

theorem root0 : Good dat [(1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-5275, 3958, -4724) (good_split (-3501, -2554, 5963) c0 (good_split (-1972, 667, -4232) c1 (good_split (-1337, 501, 5739) c2 c3))) (good_split (-4383, -7104, 5791) (good_split (-2963, 3386, -1643) c4 (good_split (-2108, -3769, 1000) c5 (good_split (-1619, 3291, -507) (good_split (5989, -409, -1402) c6 (good_split (951669709, -18171649305, 4821345000) c7 (good_split (-2161749919, 3794883202, -1841403751) c8 (good_split (-13328253058, -16325074170, 7921469835) c9 c10)))) c11))) (good_split (-3501, -2554, 5963) (good_split (-2963, 3386, -1643) (good_split (5989, -409, -1402) c12 (good_split (-11002590105, -38497705536, 31382349769) c13 c14)) (good_split (-1619, 3291, -507) (good_split (748, -253, -479) c15 (good_split (5989, -409, -1402) (good_split (7946273615111, -5522202136692, -2267073253247) c16 (good_split (-141673292377467, -154210253214000, 153448046032219) c17 c18)) c19)) c20)) (good_split (-2963, 3386, -1643) c21 (good_split (-1619, 3291, -507) (good_split (-1337, 501, 5739) (good_split (748, -253, -479) (good_split (-2342627806949, -86796383306, 2805879521107) c22 (good_split (-2304784, 7472235, -8464027) c23 c24)) c25) c26) (good_split (-1337, 501, 5739) c27 c28))))))

theorem root1 : Good dat [(1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-4383, -7104, 5791) (good_split (-3501, -2554, 5963) (good_split (-2108, -3769, 1000) (good_split (-1337, 501, 5739) (good_split (-975, -886, -432) (good_split (-777, -1375, -2797) (good_split (1050, 1010, 2019) (good_split (5989, -409, -1402) (good_split (177, -61, -735) c29 (good_split (-109646596, -105127632, -209244669) c30 c31)) c32) c33) (good_split (241, -625, -599) (good_split (748, -253, -479) (good_split (1050, 1010, 2019) (good_split (5989, -409, -1402) (good_split (9466298640013, -1982159426333, -5002223264429) c34 c35) c36) c37) c38) (good_split (5989, -409, -1402) c39 (good_split (-945938621, 665927500, 638224916) c40 c41)))) (good_split (-777, -1375, -2797) c42 (good_split (241, -625, -599) (good_split (748, -253, -479) (good_split (832, 2635, 499) c43 (good_split (109843628, 108502229, -120564400) c44 c45)) c46) (good_split (748, -253, -479) c47 (good_split (832, 2635, 499) c48 (good_split (5989, -409, -1402) c49 (good_split (-1411, 1329, 648) c50 c51))))))) (good_split (-975, -886, -432) c52 c53)) (good_split (241, -625, -599) c54 c55)) (good_split (-2108, -3769, 1000) (good_split (-1337, 501, 5739) c56 (good_split (-975, -886, -432) c57 (good_split (-777, -1375, -2797) c58 c59))) c60)) (good_split (-3501, -2554, 5963) c61 (good_split (-2108, -3769, 1000) c62 (good_split (-1337, 501, 5739) c63 c64))))

theorem root2 : Good dat [(-1, 0, 0), (0, 1, 0), (0, 0, 1)] :=
  (good_split (-5275, 3958, -4724) (good_split (-4383, -7104, 5791) (good_split (-2108, -3769, 1000) (good_split (-1972, 667, -4232) (good_split (-777, -1375, -2797) c65 (good_split (832, 2635, 499) c66 c67)) (good_split (-975, -886, -432) c68 c69)) (good_split (-1972, 667, -4232) (good_split (-975, -886, -432) c70 c71) c72)) (good_split (-3501, -2554, 5963) (good_split (-1972, 667, -4232) c73 (good_split (275, -16, 108) c74 (good_split (914401769, 209951456, 90475145) c75 c76))) c77)) (good_split (-4383, -7104, 5791) (good_split (-2963, 3386, -1643) (good_split (-2108, -3769, 1000) (good_split (-975, -886, -432) c78 c79) c80) (good_split (-2108, -3769, 1000) (good_split (-1619, 3291, -507) c81 c82) c83)) c84))

theorem root3 : Good dat [(-1, 0, 0), (0, -1, 0), (0, 0, 1)] :=
  (good_split (-5275, 3958, -4724) (good_split (-2963, 3386, -1643) (good_split (-1972, 667, -4232) (good_split (-1619, 3291, -507) (good_split (-777, -1375, -2797) (good_split (241, -625, -599) c85 (good_split (852881, -1602000, 924441) c86 c87)) c88) (good_split (241, -625, -599) (good_split (81017309, -92583398, 385310693) c89 c90) c91)) (good_split (-1619, 3291, -507) c92 c93)) (good_split (-1972, 667, -4232) c94 c95)) (good_split (-2963, 3386, -1643) c96 (good_split (-1972, 667, -4232) c97 (good_split (-1619, 3291, -507) c98 (good_split (-1337, 501, 5739) (good_split (-975, -886, -432) (good_split (-777, -1375, -2797) (good_split (241, -625, -599) (good_split (275, -16, 108) c99 c100) c101) (good_split (241, -625, -599) (good_split (275, -16, 108) (good_split (748, -253, -479) c102 c103) c104) (good_split (275, -16, 108) c105 (good_split (832, 2635, 499) c106 (good_split (1050, 1010, 2019) c107 (good_split (-28604909266933, 27272686614056, -19382724368206) c108 (good_split (185268704, 41278042, 267218171) c109 c110))))))) c111) (good_split (275, -16, 108) c112 c113))))))

theorem perm {a b : V3} (h : Good dat [a, b, (0, 0, 1)]) : Good dat [b, a, (0, 0, 1)] :=
  fun u hu hg => h u hu (by simpa [and_left_comm] using hg)

theorem good : Good dat [(0, 0, 1)] :=
  good_split (1, 0, 0) (good_split (0, 1, 0) (perm root0) (perm root1)) (good_split (0, 1, 0) (perm root2) (perm root3))

end MinimalityExtra.Small10
