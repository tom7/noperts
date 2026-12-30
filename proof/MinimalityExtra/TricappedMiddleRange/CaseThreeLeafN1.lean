module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThreeDefinitions

/-!
# The third case: certificates for leaf `N1`
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

namespace N1B

def m : PE := X 0
def p : PE := X 1
def H : PE := X 2
def b : PE := X 3
def c : PE := X 4
def Z : PE := X 5
def w : PE := X 6
def β : PE := b + w
def x : PE := m + p
def B : PE := 1 + H
def i : PE := B + β
def U : PE := c * (1 + β)
def k : PE := H + U
def V : PE := Z + w
def t : PE := x + V
def A : PE := x + t * H
def L : PE := 1 + V
def D : PE := x + (t + 1) * k
def gj : PE := 1 - c * t
def gE : PE := 1 - (x - p)
def g3 : PE := 1 + β - t * U - m
def gd : PE := 1 - c
def glH : PE := c * i - w - H
def geq : PE := L * (x - m - p) - Z * D + L * (p + t * H)
def gqe : PE := Z * D - L * (x - m - p) - L * (p + t * H)
def gx1 : PE := x - 1
def T : PE := H * (((A + Z) * (x - p + k + c * H) - c * A * (B + w)) * (c * (t * B * (1 - (x - p) + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * (x - m - p))
      - c * ((x - p + k) * A * (A * (1 - (x - p)) - Z * (x - p + H)) + c * t * H * (x - p) * (A * (1 + w) - Z * H)))
    + w * (m * (c * (t * B * (1 - (x - p) + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * (x - m - p)) - c * A * U * (t * (x - p) - p))

set_option maxRecDepth 1000000 in
/-- Multipliers, with common denominator 16384. -/
def cert : Cert := [
  (gj, [(66064, 13618), (16843010, 16384), (16843520, 13634), (16843521, 16384), (16843536, 24519),
    (33620226, 32752), (33620241, 16384), (33620736, 32768), (34669312, 38251), (34738688, 27236)]),
  (gE, [(17957136, 16384), (33619969, 16384)]),
  (gE * gj, [(16843280, 16384)]),
  (g3, [(66049, 16384), (66305, 16384), (1114626, 16384), (1179920, 16384), (2228480, 16384),
    (2228736, 16400), (16842754, 16384), (16842769, 16384), (17891329, 16384), (19005696, 16384),
    (33620225, 16384)]),
  (gd, [(65809, 16384), (66080, 2783), (66321, 11032), (66336, 16400), (16843025, 16400),
    (16843265, 16384), (16843280, 2783), (16843521, 2750), (16843536, 19150), (17892096, 2766),
    (17961473, 16400), (17961488, 16400), (33620481, 16400), (33620736, 2750), (34738688, 16400)]),
  (glH * gd, [(529, 5368), (1048834, 2750), (1049088, 8184), (1114384, 16384)]),
  (geq, [(65809, 16384), (66064, 8217), (66065, 16384), (66320, 4133), (1114369, 16384), (1114624, 16384),
    (1114625, 16384), (1114880, 16384), (1184000, 16384), (1184256, 16384), (16843009, 16384),
    (16843265, 10884)]),
  (gqe, [(66048, 13634), (70144, 16384), (131344, 16384)]),
  (gqe * gE, [(65793, 16384), (16843264, 5500)]),
  (gx1, [(66049, 16384), (70145, 16384), (131345, 16384), (131601, 13798), (1184256, 5467)]),
  (gx1 * gE, [(66305, 2766), (1180160, 5467)]),
  (gx1 * g3, [(1114624, 8184), (1114880, 16384), (1184000, 16384), (1184256, 16384)]),
  (gx1 * glH, [(65794, 16384)])]

set_option maxRecDepth 1000000 in
theorem check_T : check 16 [4, 4, 4, 3, 3, 3, 5] 29 T 16383 cert = true := by decide +kernel

theorem main {m p H b c Z w β x B i U k V t A L D : ℝ} (hm0 : 0 ≤ m) (hp0 : 0 ≤ p) (hH0 : 0 ≤ H)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hZ0 : 0 ≤ Z) (hw0 : 0 ≤ w)
    (eβ : β = b + w) (ex : x = m + p) (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β))
    (ek : k = H + U) (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (gE : 0 ≤ 1 - (x - p)) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c)
    (glH : 0 ≤ c * i - w - H) (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H))
    (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H)) (gx1 : 0 ≤ x - 1) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have hxs : ∀ y ∈ [m, p, H, b, c, Z, w], 0 ≤ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  subst eD eL eA et eV ek eU ei eB ex eβ
  exact nonneg_of_check check_T (xs := [m, p, H, b, c, Z, w]) rfl hxs
    ⟨gj, gE, mul_nonneg gE gj, g3, gd, mul_nonneg glH gd, geq, gqe, mul_nonneg gqe gE, gx1,
    mul_nonneg gx1 gE, mul_nonneg gx1 g3, mul_nonneg gx1 glH, trivial⟩

end N1B

namespace N1W

def m : PE := X 0
def p : PE := X 1
def H : PE := X 2
def β : PE := X 3
def c : PE := X 4
def Z : PE := X 5
def ω : PE := X 6
def w : PE := β + ω
def x : PE := m + p
def B : PE := 1 + H
def i : PE := B + β
def U : PE := c * (1 + β)
def k : PE := H + U
def V : PE := Z + w
def t : PE := x + V
def A : PE := x + t * H
def L : PE := 1 + V
def D : PE := x + (t + 1) * k
def gj : PE := 1 - c * t
def gE : PE := 1 - (x - p)
def g3 : PE := 1 + β - t * U - m
def gd : PE := 1 - c
def glH : PE := c * i - w - H
def geq : PE := L * (x - m - p) - Z * D + L * (p + t * H)
def gqe : PE := Z * D - L * (x - m - p) - L * (p + t * H)
def gs : PE := i * Z - A * (w - β)
def gb1 : PE := A * (A * (1 - (x - (x - 1))) * ((1 - c) * (x - (x - 1)) + k) + L * c * (k * V + (1 - c) * (x * (1 - (x - (x - 1))) + H * (x - 1)))
      - ((x - (x - 1) + k) * (k * V + (1 - c) * (x * (1 - (x - (x - 1))) + H * (x - 1))) - t * H * (x - (x - 1)) * ((1 - c) * (x - (x - 1)) + k)))
    - Z * (((x - (x - 1) + k) * (k * V + (1 - c) * (x * (1 - (x - (x - 1))) + H * (x - 1))) - t * H * (x - (x - 1)) * ((1 - c) * (x - (x - 1)) + k))
      + A * ((x - (x - 1) + H) * ((1 - c) * (x - (x - 1)) + k) + c * (k * V + (1 - c) * (x * (1 - (x - (x - 1))) + H * (x - 1))))
      + H * c * (k * V + (1 - c) * (x * (1 - (x - (x - 1))) + H * (x - 1))))
def gx1 : PE := x - 1
def T : PE := H * (((A + Z) * (x - p + k + c * H) - c * A * (B + w)) * (c * (t * B * (1 - (x - p) + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * (x - m - p))
      - c * ((x - p + k) * A * (A * (1 - (x - p)) - Z * (x - p + H)) + c * t * H * (x - p) * (A * (1 + w) - Z * H)))
    + w * (m * (c * (t * B * (1 - (x - p) + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * (x - m - p)) - c * A * U * (t * (x - p) - p))

set_option maxRecDepth 1000000 in
/-- Multipliers, with common denominator 16384. -/
def cert : Cert := [
  (gj, [(74001, 22637), (1053184, 1231), (1123072, 14867), (16847360, 9467), (16847377, 16400),
    (16851201, 10114), (16908289, 160), (33620480, 520)]),
  (gE, [(73729, 16384)]),
  (g3, [(528, 1247), (65538, 141), (65553, 158), (65793, 1441), (65808, 4014), (66049, 24022),
    (66064, 9696), (66305, 17459), (66320, 16720), (66561, 1263), (69634, 16384), (69649, 16384),
    (69890, 16400), (70144, 508), (70400, 17426), (73985, 16384), (1048833, 1247), (1114113, 227),
    (1114368, 3083), (1114370, 11637), (1114626, 16384), (1114640, 16400), (1114881, 15342),
    (1118209, 16384), (1118465, 12845), (1179904, 9249), (1179905, 9266), (1179920, 12722), (2228224, 303),
    (16842754, 16384), (16842769, 16384), (16843009, 11926), (16843010, 32784), (16843025, 32784),
    (16843264, 4014), (16843265, 28937), (16843266, 16400), (16843280, 36973), (16843520, 17647),
    (16843521, 32784), (16843536, 32784), (16846849, 32928), (16847105, 22654), (16847361, 21448),
    (16847616, 32784), (16908304, 320), (16912640, 622), (17891329, 16384), (17891584, 1231),
    (17891585, 32768), (17891840, 20237), (17891841, 32784), (17892096, 35360), (17956864, 92),
    (17957120, 336), (33619969, 16544), (33620225, 16384), (33620480, 1554), (33620481, 16400),
    (33620736, 23713), (33685760, 320)]),
  (g3 * gE, [(66064, 11021)]),
  (gd, [(69890, 15278), (1179920, 3473), (1184016, 3456)]),
  (gd * gE, [(1048848, 1231)]),
  (glH, [(769, 1263), (784, 1263), (65538, 141), (66048, 151), (1114113, 151), (1118208, 16),
    (16777984, 1263)]),
  (gd * gd, [(1114113, 76)]),
  (glH * gd, [(273, 2334), (4864, 1263), (1048833, 1263), (1114113, 92)]),
  (geq, [(65809, 13105), (66065, 16384), (66320, 13874), (69889, 10114), (70145, 16384), (70400, 1533),
    (1114369, 16384), (1114624, 16400), (1114625, 16384), (1114880, 16384)]),
  (gqe, [(257, 1247), (512, 2510), (65537, 211), (65792, 4350), (66048, 12571), (66304, 1550),
    (131329, 9249), (131344, 12706), (1179648, 286), (16843008, 162), (16843264, 1263)]),
  (g3 * glH, [(16842753, 160)]),
  (gs, [(65809, 13121), (66064, 1263), (66065, 16400), (66320, 13890), (69889, 10147), (70144, 20076),
    (131344, 6295), (131600, 24716), (135424, 3977), (135440, 14732), (135680, 7592), (139520, 17631),
    (1114369, 16384), (1114624, 17664), (1114625, 16384), (1114880, 16384), (1180160, 20869),
    (1184256, 13808), (16908560, 16), (16908800, 9071), (16912896, 9071)]),
  (gs * gE, [(131329, 5793), (196864, 320)]),
  (gd * gs, [(131344, 320)]),
  (g3 * gs, [(1179904, 16384), (16908544, 16384)]),
  (gb1, [(256, 1247), (65536, 320)]),
  (gx1, [(513, 1247), (65538, 141), (65793, 1474), (66049, 19080), (66064, 3205), (66305, 3690),
    (66320, 1552), (70400, 5208), (70402, 1263), (70657, 2510), (131074, 141), (131330, 15117),
    (131345, 16081), (1049088, 1263), (1049344, 2510), (1114368, 3419), (1114624, 3165), (1179904, 13615),
    (1179905, 1029), (16843009, 10325), (16843520, 5428)]),
  (gx1 * gE, [(1118464, 1517), (1180160, 11021)]),
  (gx1 * g3, [(1114369, 4764), (1114880, 2543)]),
  (gx1 * glH * gE, [(66048, 151)]),
  (gx1 * gd, [(65793, 303), (1049600, 1247), (16847360, 2143)])]

set_option maxRecDepth 1000000 in
theorem check_T : check 16 [4, 4, 4, 5, 3, 3, 4] 29 T 16383 cert = true := by decide +kernel

theorem main {m p H β c Z ω w x B i U k V t A L D : ℝ} (hm0 : 0 ≤ m) (hp0 : 0 ≤ p) (hH0 : 0 ≤ H)
    (hβ0 : 0 ≤ β) (hc0 : 0 ≤ c) (hZ0 : 0 ≤ Z) (hω0 : 0 ≤ ω)
    (ew : w = β + ω) (ex : x = m + p) (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β))
    (ek : k = H + U) (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (gE : 0 ≤ 1 - (x - p)) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c)
    (glH : 0 ≤ c * i - w - H) (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H))
    (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H)) (gs : 0 ≤ i * Z - A * (w - β))
    (gb1 : 0 ≤ rb x t A L V k H c Z (x - 1)) (gx1 : 0 ≤ x - 1) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have hxs : ∀ y ∈ [m, p, H, β, c, Z, ω], 0 ≤ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  subst eD eL eA et eV ek eU ei eB ex ew
  exact nonneg_of_check check_T (xs := [m, p, H, β, c, Z, ω]) rfl hxs
    ⟨gj, gE, g3, mul_nonneg g3 gE, gd, mul_nonneg gd gE, glH, mul_nonneg gd gd, mul_nonneg glH gd, geq,
    gqe, mul_nonneg g3 glH, gs, mul_nonneg gs gE, mul_nonneg gd gs, mul_nonneg g3 gs, gb1, gx1,
    mul_nonneg gx1 gE, mul_nonneg gx1 g3, mul_nonneg (mul_nonneg gx1 glH) gE, mul_nonneg gx1 gd, trivial⟩

end N1W

theorem N1 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gx1 : 0 ≤ x - 1)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gD1 : 0 ≤ rD A V i β H c Z w 1)
    (gb1 : 0 ≤ rb x t A L V k H c Z (x - 1)) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have gm : 0 ≤ m := hm
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    exact N1B.main hm hp hH s0 hc hZ hw es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe gx1
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    exact N1W.main hm hp hH hβ hc hZ s0 es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe gs gb1 gx1

end MinimalityExtra.TricappedMiddleRange.CaseThree
