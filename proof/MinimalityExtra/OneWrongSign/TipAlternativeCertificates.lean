module

public import MinimalityExtra.PolynomialCertificates

/-!
# The tip alternative: the inequality in six letters

Letters `p, t, g, d, H, Z, j ≥ 0` with `g = (1 - t) a` and `1 = p + (t + g) + (t + d + H) + Z`.  Two
    certificates, for
`p R ≤ k q` (with the corner row `C`) and for `k q ≤ p R` (with the row `X`).  Each multiplier is a
    polynomial with
nonnegative coefficients; no products of two rows are needed.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.Tip

open PosCert PosCert.PE

namespace Poly

def p : PE := X 0
def t : PE := X 1
def g : PE := X 2
def d : PE := X 3
def H : PE := X 4
def Z : PE := X 5
def j : PE := X 6
def o : PE := p + t + t + g + d + H + Z
def D : PE := t + d
def r : PE := D + H
def R : PE := o - r
def k : PE := o - D
def q : PE := t + g
def m : PE := k - p
def u : PE := o - t
def K : PE := (o - p) * u + p * g
def Y : PE := k * o - p * R
def h : PE := H * o + R * t
def A : PE := h + r * j * o
def e1 : PE := r * u + g * k
def e2 : PE := r * u + g * p
def e3 : PE := r * u + g * R
def L1 : PE := p * k * m * u * o * o + p * R * t * m * u * o + Y * K * A
def g1 : PE := 1
def gB : PE := (p * R * t * m * u * o + Y * K * A) * e1 - (r * (o - p) * u + g * p * D) * (k * m * u) * o * o
def gPX : PE := p * R * g * m * m * o - e2 * (p * r * h + r * Y * j * o)
def gP : PE := (D * u + g * k) * A * (d * K - g * m * j * o) + d * H * m * u * (t * u - g * j * o) * o
def gC : PE := p * k * (k * K * A - H * m * u * j * o * o) * o - (k * q - p * R) * (k * m * u * o * o * o -
    L1)
def gX : PE := p * R - Y * j
def gN : PE := h * e1 * u + (r * e1 * u * o + p * g * m * e3) * j - (q + H) * (e2 * u * o - p * g * e1)
def gS1 : PE := k * q - p * R
def gS2 : PE := p * R - k * q
def T0 : PE := (1 - 1) - g * p * p * e1 * d * m

def cert1 : Cert := [
  (gB, [(2, 57758), (1025, 111741), (2048, 31090), (32769, 45676), (33792, 181412),
    (1048577, 26083), (1049600, 13700), (2097152, 24673), (33587200, 15832), (1073741826, 10825),
    (1073742849, 297911), (1073774593, 45084), (1073775616, 199363), (1074791424, 126367)]),
  (gPX, [(35, 455009), (66, 235593), (32771, 420924), (32833, 212690), (33794, 452680),
    (33825, 897638), (33856, 757128), (34817, 1182982), (35840, 258938), (65538, 500107),
    (66561, 3227756), (67584, 2760373), (99328, 1270736), (131072, 117193), (1048579, 35702),
    (1048610, 598041), (1048641, 117428), (1049602, 136785), (1050625, 101279), (1051648, 28428),
    (1081346, 170740), (1082400, 712497), (1083392, 697051), (1114113, 643148), (1115136, 1432434),
    (2097185, 1158499), (2097216, 210271), (2098177, 90795), (2099200, 110314), (2162688, 1007973),
    (3145729, 36026), (3146752, 70107), (4194304, 110702), (33554466, 236793), (33587202, 534215),
    (33587264, 306972), (34603010, 117538), (34603041, 209837), (35651585, 217584), (35651616, 82508),
    (35684352, 333581), (67141633, 610833), (67174400, 426693), (69206016, 36473), (100696064, 106623),
    (101711872, 26844), (1073741859, 116999), (1073741890, 33424), (1073742882, 407357), (1073742913, 943454),
    (1073743905, 1353962), (1073774595, 362036), (1073774657, 453272), (1073775618, 1245300), (1073775680,
        2254679),
    (1073776641, 1072838), (1073807362, 254274), (1073808385, 1173579), (1073809408, 1886381), (1073840129,
        153171),
    (1073841152, 332324), (1074790403, 205923), (1074791426, 677683), (1074791457, 546819), (1074791488,
        510254),
    (1074792449, 1003024), (1074793472, 455712), (1074824193, 1945659), (1074825216, 1597563), (1074856960,
        718943),
    (1075838978, 158454), (1075840001, 259780), (1075840032, 603962), (1075841024, 437967), (1075871745,
        1001794),
    (1075872768, 1293341), (1076888576, 330308), (1107296290, 76813), (1107297313, 1115178), (1107329026,
        262638),
    (1107329057, 366926), (1107330080, 3086094), (1108345857, 1520676), (1108346880, 823466), (1140850721,
        43157),
    (1140884480, 1465760), (1141899265, 1400117), (1141900288, 476804), (1174437888, 59645)]),
  (gP, [(3, 258754), (1026, 795586), (1057, 387889), (1088, 360513), (2049, 588106),
    (3072, 67523), (33793, 1293212), (34816, 1307336), (1048578, 499921), (1049601, 655494),
    (1049632, 330969), (1050624, 45040), (1082368, 159424), (2097153, 468681), (2098176, 196078),
    (33554434, 359936), (33555457, 952952), (33555488, 305501), (34604032, 571350), (67108865, 431824),
    (67109888, 407687), (68157440, 106072), (100663296, 82813)]),
  (gS1, [(32837, 41121), (39936, 25189), (65573, 46720), (1081381, 95334), (1083427, 847383),
    (1087488, 138579), (1114117, 46720), (2129925, 54213), (2132002, 874682), (2135040, 200685),
    (3145733, 7546), (3182592, 356535), (5242883, 11394), (5276673, 251378), (6291458, 44595),
    (34635781, 16147), (34668548, 88100), (1073741894, 7208), (1073741925, 27562), (1073742886, 9623),
    (1073742917, 59969), (1073743878, 2396), (1073743909, 42044), (1073744901, 9584), (1073745924, 14376),
    (1073746947, 9584), (1073747970, 2396), (1073774630, 4831), (1073774661, 121162), (1073775622, 3781),
    (1073775653, 114046), (1073777730, 2977145), (1073807397, 155396), (1073808389, 139284), (1073840133,
        52213),
    (1073841156, 208027), (1074790438, 12019), (1074790469, 321935), (1074791430, 9623), (1074791461, 164908),
    (1074797568, 36429), (1074823174, 4831), (1074823205, 320136), (1074824197, 135607), (1074855941, 183978),
    (1075838982, 4812), (1075839013, 193857), (1075840005, 72313), (1075871749, 163951), (1076887557, 51719),
    (1080034305, 380346), (1081081857, 93543), (1107296294, 7227), (1107296325, 47970), (1107297286, 4792),
    (1107297317, 90622), (1107298309, 28752), (1107299332, 57504), (1107300355, 47920), (1107301378, 14376),
    (1107329030, 2436), (1107329061, 70276), (1107361797, 160380), (1107361828, 221487), (1107394564, 133265),
    (1108344838, 7227), (1108344869, 102211), (1108345861, 100482), (1108377605, 45950), (1108410372, 134701),
    (1109393413, 27474), (1109393444, 375417), (1109394436, 243605), (1110441988, 98628), (1140850694, 2396),
    (1140850725, 32420), (1140850756, 97094), (1140851717, 28752), (1140852740, 86256), (1140853763, 95840),
    (1140854786, 35940), (1140883461, 6065), (1140883492, 134540), (1140884484, 143359), (1141899269, 25233),
    (1141899300, 288645), (1141932036, 25068), (1174405125, 9584), (1174405156, 50434), (1174405187, 31209),
    (1174406148, 57504), (1174407171, 95840), (1174408194, 47920), (1174470659, 102916), (1175453700, 21640),
    (1175453731, 76711), (1207959556, 14376), (1207960579, 47920), (1207961602, 35940), (1241513987, 9584),
    (1241515010, 14376), (1275068418, 2396), (2147483718, 4812), (2147483749, 36944), (2147484710, 4831),
    (2147484741, 40889), (2147485733, 16930), (2147516454, 7227), (2147516485, 45681), (2147517446, 4831),
    (2147517477, 57819), (2147518469, 16930), (2147549190, 2416), (2147549221, 26514), (2147550213, 16930),
    (2147581957, 4845), (2148532262, 4831), (2148532293, 66161), (2148533254, 2713), (2148533285, 66320),
    (2148534277, 4951), (2148564998, 4831), (2148565029, 120343), (2148566021, 63924), (2148597765, 51786),
    (2149580837, 72266), (2149581829, 32619), (2149613573, 79454), (2150629381, 30117), (2181038118, 2436),
    (2181038149, 26494), (2181039141, 21841), (2181070854, 2436), (2181070885, 38612), (2181071877, 21841),
    (2181103621, 12257), (2182086693, 27553), (2182119429, 17049), (2214592549, 7558), (2214592580, 54408),
    (2214593572, 45241), (2214625285, 7307), (2214625316, 82421), (2214626308, 45241), (2214658052, 27874),
    (2215673860, 34463), (2216690691, 226592), (2248146980, 7188), (2248147011, 62251), (2248148003, 101271),
    (2248179716, 7439), (2248179747, 102357), (2248180739, 57902), (2248212483, 40496), (2249195555, 52884),
    (2249228291, 59152), (2281701411, 2951), (2281701442, 43170), (2281734147, 2951), (2281734178, 76201),
    (2281735170, 43725), (2281766914, 33031), (2282749986, 54082), (2282750978, 34185), (2282782722, 59152),
    (2283798530, 23213), (2283800576, 841812), (2315255873, 13776), (2315256865, 58057), (2315288609, 25157),
    (2315289601, 14332), (2315321345, 11381), (2316304417, 25157), (2316305409, 14332), (2316337153, 22761),
    (2317352961, 11381), (2317353984, 310403)]),
  (gN, [(1059, 370984), (34849, 474298), (35841, 383151), (36864, 369259), (1048580, 45720),
    (1081347, 654370), (1082370, 817912), (1083393, 925850), (1084416, 996041), (1115137, 4174553),
    (1116160, 3351422), (1147904, 1126082), (2097155, 23159), (2163712, 524165), (2195456, 431036),
    (4227072, 151805), (1073774627, 613842), (1073775619, 334878), (1073775650, 416766), (1073777665, 768957),
    (1073778688, 490581), (1073807363, 241711), (1073808386, 457959), (1073810432, 885006), (1074790404,
        34856),
    (1074823171, 725431), (1075838979, 296613), (1075841025, 161632), (1075842048, 204844), (1075873792,
        699531),
    (1076887554, 147609), (1076889600, 100230), (1076921344, 888190), (1077937152, 187664), (1107329027,
        51046)]),
  (gC, [(32769, 52160), (1048577, 32626), (1073741826, 2396), (1073775616, 84645)])]

def T1 : PE := T0 * o * o * o

set_option maxRecDepth 100000 in
theorem check1 : check 32 [10, 8, 9, 10, 10, 8, 2] 46 T1 65535 cert1 = true := by decide +kernel

set_option linter.unusedVariables false in
set_option linter.unusedSimpArgs false in
theorem main1 {p t g d H Z j D r R k q m u K Y h A e1 e2 e3 L1 : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hj : 0 ≤ j) (h1 : p + t + t + g + d + H + Z = 1)
    (eD : D = t + d) (er : r = D + H) (eR : R = 1 - r) (ek : k = 1 - D) (eq : q = t + g) (em : m = k - p)
        (eu : u = 1 - t) (eK : K = (1 - p) * u + p * g) (eY : Y = k - p * R) (eh : h = H + R * t) (eA : A =
        h + r * j) (eE1 : e1 = r * u + g * k) (eE2 : e2 = r * u + g * p) (eE3 : e3 = r * u + g * R) (eL1 :
        L1 = p * k * m * u + p * R * t * m * u + Y * K * A)
    (hB : 0 ≤ (p * R * t * m * u + Y * K * A) * e1 - (r * (1 - p) * u + g * p * D) * (k * m * u))
    (hPX : 0 ≤ p * R * g * m * m - e2 * (p * r * h + r * Y * j))
    (hP : 0 ≤ (D * u + g * k) * A * (d * K - g * m * j) + d * H * m * u * (t * u - g * j))
    (hS1 : 0 ≤ k * q - p * R)
    (hN : 0 ≤ h * e1 * u + (r * e1 * u + p * g * m * e3) * j - (q + H) * (e2 * u - p * g * e1))
    (hC : 0 ≤ p * k * (k * K * A - H * m * u * j) - (k * q - p * R) * (k * m * u - L1)) :
    g * p * p * e1 * d * m ≤ 0 := by
  have hc := nonneg_of_check check1 (xs := [p, t, g, d, H, Z, j]) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hp, ht, hg, hd, hH, hZ, hj⟩)
  have vp : Poly.p.eval [p, t, g, d, H, Z, j] = p := rfl
  have vt : Poly.t.eval [p, t, g, d, H, Z, j] = t := rfl
  have vg : Poly.g.eval [p, t, g, d, H, Z, j] = g := rfl
  have vd : Poly.d.eval [p, t, g, d, H, Z, j] = d := rfl
  have vH : Poly.H.eval [p, t, g, d, H, Z, j] = H := rfl
  have vj : Poly.j.eval [p, t, g, d, H, Z, j] = j := rfl
  have vo : Poly.o.eval [p, t, g, d, H, Z, j] = 1 := by
    rw [← h1]; rfl
  have vD : Poly.D.eval [p, t, g, d, H, Z, j] = D := by
    rw [Poly.D, eD]; simp only [eval_add, eval_sub, eval_mul, vt, vd]
  have vr : Poly.r.eval [p, t, g, d, H, Z, j] = r := by
    rw [Poly.r, er]; simp only [eval_add, eval_sub, eval_mul, vH, vD]
  have vR : Poly.R.eval [p, t, g, d, H, Z, j] = R := by
    rw [Poly.R, eR]; simp only [eval_add, eval_sub, eval_mul, vo, vr]
  have vk : Poly.k.eval [p, t, g, d, H, Z, j] = k := by
    rw [Poly.k, ek]; simp only [eval_add, eval_sub, eval_mul, vo, vD]
  have vq : Poly.q.eval [p, t, g, d, H, Z, j] = q := by
    rw [Poly.q, eq]; simp only [eval_add, eval_sub, eval_mul, vt, vg]
  have vm : Poly.m.eval [p, t, g, d, H, Z, j] = m := by
    rw [Poly.m, em]; simp only [eval_add, eval_sub, eval_mul, vp, vk]
  have vu : Poly.u.eval [p, t, g, d, H, Z, j] = u := by
    rw [Poly.u, eu]; simp only [eval_add, eval_sub, eval_mul, vt, vo]
  have vK : Poly.K.eval [p, t, g, d, H, Z, j] = K := by
    rw [Poly.K, eK]; simp only [eval_add, eval_sub, eval_mul, vp, vg, vo, vu]
  have vY : Poly.Y.eval [p, t, g, d, H, Z, j] = Y := by
    rw [Poly.Y, eY]; simp only [eval_add, eval_sub, eval_mul, vp, vo, vR, vk]; ring
  have vh : Poly.h.eval [p, t, g, d, H, Z, j] = h := by
    rw [Poly.h, eh]; simp only [eval_add, eval_sub, eval_mul, vt, vH, vo, vR]; ring
  have vA : Poly.A.eval [p, t, g, d, H, Z, j] = A := by
    rw [Poly.A, eA]; simp only [eval_add, eval_sub, eval_mul, vj, vo, vr, vh]; ring
  have ve1 : Poly.e1.eval [p, t, g, d, H, Z, j] = e1 := by
    rw [Poly.e1, eE1]; simp only [eval_add, eval_sub, eval_mul, vg, vr, vk, vu]
  have ve2 : Poly.e2.eval [p, t, g, d, H, Z, j] = e2 := by
    rw [Poly.e2, eE2]; simp only [eval_add, eval_sub, eval_mul, vp, vg, vr, vu]
  have ve3 : Poly.e3.eval [p, t, g, d, H, Z, j] = e3 := by
    rw [Poly.e3, eE3]; simp only [eval_add, eval_sub, eval_mul, vg, vr, vR, vu]
  have vL1 : Poly.L1.eval [p, t, g, d, H, Z, j] = L1 := by
    rw [Poly.L1, eL1]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vo, vR, vk, vm, vu, vK, vY, vA]; ring
  have wB : 0 ≤ Poly.gB.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hB ?_
    rw [Poly.gB]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wPX : 0 ≤ Poly.gPX.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hPX ?_
    rw [Poly.gPX]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wP : 0 ≤ Poly.gP.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hP ?_
    rw [Poly.gP]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wS1 : 0 ≤ Poly.gS1.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hS1 ?_
    rw [Poly.gS1]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]
  have wN : 0 ≤ Poly.gN.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hN ?_
    rw [Poly.gN]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wC : 0 ≤ Poly.gC.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hC ?_
    rw [Poly.gC]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wT : Poly.T1.eval [p, t, g, d, H, Z, j] = -(g * p * p * e1 * d * m) := by
    rw [Poly.T1, Poly.T0]; simp only [eval_add, eval_sub, eval_mul, eval_one, vp, vt, vg, vd, vH, vj, vo,
        vD, vr, vR, vk, vq, vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have h2 := hc ⟨wB, wPX, wP, wS1, wN, wC, trivial⟩
  rw [wT] at h2
  linarith

def cert2 : Cert := [
  (gB, [(1, 22526), (1073741825, 33239)]),
  (gPX, [(65, 55351), (1057, 30075), (32770, 127908), (32801, 41507), (34816, 22496),
    (65537, 229211), (98304, 10821), (1048609, 128912), (1049601, 11158), (1081345, 17111),
    (1082368, 35209), (1114112, 137975), (3145728, 19003), (33619968, 317494), (34635776, 11355),
    (1073741858, 83296), (1073741889, 103582), (1073742881, 76909), (1073743904, 18941), (1073774594, 120323),
    (1073774625, 42122), (1073775617, 82308), (1073776640, 10683), (1073807361, 79181), (1074790402, 99926),
    (1074790433, 105079), (1074791425, 105899), (1074792448, 18941), (1074823169, 109958), (1076887552,
        15815),
    (1107296289, 238721), (1107329025, 225083), (1108344833, 312178)]),
  (gP, [(2, 105329), (33, 76421), (1025, 41497), (1048577, 98773), (33554433, 150927)]),
  (gS2, [(3107, 72424), (4130, 46706), (33828, 89893), (34820, 54412), (34851, 72800),
    (35843, 46940), (67587, 232854), (1051682, 93696), (1052674, 11263), (1082372, 69144),
    (1082403, 614104), (1083395, 286644), (1115139, 210561), (2100226, 33276), (2130947, 643472),
    (2130978, 314372), (2131970, 454942), (2163714, 1122536), (3147778, 38729), (3148801, 19213),
    (3178499, 70159), (3179522, 573149), (3180545, 93978), (3211266, 151576), (3211297, 602655),
    (3212289, 671710), (4194307, 67525), (4195330, 117983), (4196353, 57219), (4228097, 116431),
    (1073777667, 42687), (1073778690, 16975), (1074792452, 23668), (1074793475, 34259), (1074794498, 26695),
    (1075872771, 911992), (1075905538, 554311), (1076888579, 169517), (1076921346, 742736), (1077937154,
        339218),
    (2147552289, 146420), (2147553281, 36647), (2147585025, 64125)]),
  (gN, [(1027, 9465), (1081346, 229298), (1083392, 22391), (1114144, 233565), (2162688, 98678),
    (1073774626, 128740), (1073807362, 45927), (1074823170, 171348)]),
  (gX, [(3076, 9465), (67618, 301479), (67649, 351747), (68610, 159871), (100354, 179268),
    (1050628, 31886), (1050659, 184221), (1051651, 44894), (1116162, 208431), (2098180, 44947),
    (2099203, 144410), (2099234, 506748), (2100226, 24731), (3146755, 179996), (3147778, 85291),
    (3179522, 206663), (4195330, 102950), (4196353, 48822), (4227074, 410939), (5242882, 7890),
    (5243905, 82975), (34605059, 245765), (36702209, 193192), (37749761, 181191), (1075840004, 35174),
    (1107296324, 46102), (1107297316, 33868), (1108344868, 33553), (1108345860, 46569), (1140850755, 87377),
    (1140851747, 100136), (1140883460, 33239), (1141899268, 16777), (1141899299, 183075), (1141900291,
        256778),
    (1142947843, 99926), (1174405186, 112579), (1174406178, 148397), (1174406209, 125201), (1174437891,
        101885),
    (1174437922, 199852), (1174438914, 135446), (1174438945, 122899), (1174470658, 99926), (1174471681,
        55270),
    (1175453730, 216838), (1175454722, 336635), (1175454753, 446127), (1175486466, 199852), (1175487489,
        382297),
    (1176502274, 100031), (1176503297, 498950), (1207959617, 33344), (1207960609, 52132), (1207992353, 66687),
    (1207993345, 73989), (1208025089, 33344), (1209008161, 66687), (1209009153, 33448), (1209040897, 66687),
    (1210056705, 33344)])]

def T2 : PE := T0 * o * o

set_option maxRecDepth 100000 in
theorem check2 : check 32 [8, 8, 7, 9, 9, 7, 2] 41 T2 65535 cert2 = true := by decide +kernel

set_option linter.unusedVariables false in
set_option linter.unusedSimpArgs false in
theorem main2 {p t g d H Z j D r R k q m u K Y h A e1 e2 e3 L1 : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hj : 0 ≤ j) (h1 : p + t + t + g + d + H + Z = 1)
    (eD : D = t + d) (er : r = D + H) (eR : R = 1 - r) (ek : k = 1 - D) (eq : q = t + g) (em : m = k - p)
        (eu : u = 1 - t) (eK : K = (1 - p) * u + p * g) (eY : Y = k - p * R) (eh : h = H + R * t) (eA : A =
        h + r * j) (eE1 : e1 = r * u + g * k) (eE2 : e2 = r * u + g * p) (eE3 : e3 = r * u + g * R) (eL1 :
        L1 = p * k * m * u + p * R * t * m * u + Y * K * A)
    (hB : 0 ≤ (p * R * t * m * u + Y * K * A) * e1 - (r * (1 - p) * u + g * p * D) * (k * m * u))
    (hPX : 0 ≤ p * R * g * m * m - e2 * (p * r * h + r * Y * j))
    (hP : 0 ≤ (D * u + g * k) * A * (d * K - g * m * j) + d * H * m * u * (t * u - g * j))
    (hS2 : 0 ≤ p * R - k * q)
    (hN : 0 ≤ h * e1 * u + (r * e1 * u + p * g * m * e3) * j - (q + H) * (e2 * u - p * g * e1))
    (hX : 0 ≤ p * R - Y * j) :
    g * p * p * e1 * d * m ≤ 0 := by
  have hc := nonneg_of_check check2 (xs := [p, t, g, d, H, Z, j]) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hp, ht, hg, hd, hH, hZ, hj⟩)
  have vp : Poly.p.eval [p, t, g, d, H, Z, j] = p := rfl
  have vt : Poly.t.eval [p, t, g, d, H, Z, j] = t := rfl
  have vg : Poly.g.eval [p, t, g, d, H, Z, j] = g := rfl
  have vd : Poly.d.eval [p, t, g, d, H, Z, j] = d := rfl
  have vH : Poly.H.eval [p, t, g, d, H, Z, j] = H := rfl
  have vj : Poly.j.eval [p, t, g, d, H, Z, j] = j := rfl
  have vo : Poly.o.eval [p, t, g, d, H, Z, j] = 1 := by
    rw [← h1]; rfl
  have vD : Poly.D.eval [p, t, g, d, H, Z, j] = D := by
    rw [Poly.D, eD]; simp only [eval_add, eval_sub, eval_mul, vt, vd]
  have vr : Poly.r.eval [p, t, g, d, H, Z, j] = r := by
    rw [Poly.r, er]; simp only [eval_add, eval_sub, eval_mul, vH, vD]
  have vR : Poly.R.eval [p, t, g, d, H, Z, j] = R := by
    rw [Poly.R, eR]; simp only [eval_add, eval_sub, eval_mul, vo, vr]
  have vk : Poly.k.eval [p, t, g, d, H, Z, j] = k := by
    rw [Poly.k, ek]; simp only [eval_add, eval_sub, eval_mul, vo, vD]
  have vq : Poly.q.eval [p, t, g, d, H, Z, j] = q := by
    rw [Poly.q, eq]; simp only [eval_add, eval_sub, eval_mul, vt, vg]
  have vm : Poly.m.eval [p, t, g, d, H, Z, j] = m := by
    rw [Poly.m, em]; simp only [eval_add, eval_sub, eval_mul, vp, vk]
  have vu : Poly.u.eval [p, t, g, d, H, Z, j] = u := by
    rw [Poly.u, eu]; simp only [eval_add, eval_sub, eval_mul, vt, vo]
  have vK : Poly.K.eval [p, t, g, d, H, Z, j] = K := by
    rw [Poly.K, eK]; simp only [eval_add, eval_sub, eval_mul, vp, vg, vo, vu]
  have vY : Poly.Y.eval [p, t, g, d, H, Z, j] = Y := by
    rw [Poly.Y, eY]; simp only [eval_add, eval_sub, eval_mul, vp, vo, vR, vk]; ring
  have vh : Poly.h.eval [p, t, g, d, H, Z, j] = h := by
    rw [Poly.h, eh]; simp only [eval_add, eval_sub, eval_mul, vt, vH, vo, vR]; ring
  have vA : Poly.A.eval [p, t, g, d, H, Z, j] = A := by
    rw [Poly.A, eA]; simp only [eval_add, eval_sub, eval_mul, vj, vo, vr, vh]; ring
  have ve1 : Poly.e1.eval [p, t, g, d, H, Z, j] = e1 := by
    rw [Poly.e1, eE1]; simp only [eval_add, eval_sub, eval_mul, vg, vr, vk, vu]
  have ve2 : Poly.e2.eval [p, t, g, d, H, Z, j] = e2 := by
    rw [Poly.e2, eE2]; simp only [eval_add, eval_sub, eval_mul, vp, vg, vr, vu]
  have ve3 : Poly.e3.eval [p, t, g, d, H, Z, j] = e3 := by
    rw [Poly.e3, eE3]; simp only [eval_add, eval_sub, eval_mul, vg, vr, vR, vu]
  have vL1 : Poly.L1.eval [p, t, g, d, H, Z, j] = L1 := by
    rw [Poly.L1, eL1]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vo, vR, vk, vm, vu, vK, vY, vA]; ring
  have wB : 0 ≤ Poly.gB.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hB ?_
    rw [Poly.gB]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wPX : 0 ≤ Poly.gPX.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hPX ?_
    rw [Poly.gPX]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wP : 0 ≤ Poly.gP.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hP ?_
    rw [Poly.gP]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wS2 : 0 ≤ Poly.gS2.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hS2 ?_
    rw [Poly.gS2]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]
  have wN : 0 ≤ Poly.gN.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hN ?_
    rw [Poly.gN]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have wX : 0 ≤ Poly.gX.eval [p, t, g, d, H, Z, j] := by
    refine le_of_le_of_eq hX ?_
    rw [Poly.gX]; simp only [eval_add, eval_sub, eval_mul, vp, vt, vg, vd, vH, vj, vo, vD, vr, vR, vk, vq,
        vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]
  have wT : Poly.T2.eval [p, t, g, d, H, Z, j] = -(g * p * p * e1 * d * m) := by
    rw [Poly.T2, Poly.T0]; simp only [eval_add, eval_sub, eval_mul, eval_one, vp, vt, vg, vd, vH, vj, vo,
        vD, vr, vR, vk, vq, vm, vu, vK, vY, vh, vA, ve1, ve2, ve3, vL1]; ring
  have h2 := hc ⟨wB, wPX, wP, wS2, wN, wX, trivial⟩
  rw [wT] at h2
  linarith

end Poly

end MinimalityExtra.WrongSign.Tip
