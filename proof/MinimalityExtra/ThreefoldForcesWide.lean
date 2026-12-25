module

public import MinimalityExtra.ThreefoldForces
public import MinimalityExtra.ThreefoldRigidViews
import Mathlib.Tactic

/-!
# Forces for the views of a solid with a three-fold axis: a second tetrahedron of parameters

`ThreefoldRigid.systems1` is the counterpart of `ThreefoldRigid.systems` for the tetrahedron `InT1`. Two of its faces lie in the planes `g = 0` and `x - z = 1 / 2`.
The matrices for the triangles `A P B`, `B N C`, `P N B`, `H Z W` are linear in the parameters. The cone over `H, Z, W, U` is cut along `H W` here, and not along `Z U`.
-/

@[expose] public section

namespace ThreefoldRigid

/-! ### The data -/

/-- The tetrahedron `InT1`. -/
def simplex1 : Simplex := ⟨10000, ⟨7768, 7883, 8035, 8011⟩, ⟨2768, 2883, 2591, 3011⟩, ⟨0, 0, 0, -283⟩⟩

/-- The triangle `A, B, C`. -/
def wideABC : Cell := ⟨false, 128, .A, .B, .C, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-128, -256, 32, 16, 36, 0⟩, ⟨-128, -179, 60, 128, -128, 77⟩, ⟨128, -128, -24, -128, -36, -128⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-128, 256, 132, -16, 6, 0⟩, ⟨-128, 179, 128, -128, -128, -77⟩, ⟨-128, -128, 120, -128, -106, -128⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-128, 384, 66, -16, -128, -128⟩, ⟨-128, 230, -128, -128, -128, -128⟩, ⟨-128, -128, -128, -128, -128, 60⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨-128, -128, -4, 16, -128, -128⟩, ⟨-128, -128, 128, 128, -128, 26⟩, ⟨-128, 84, -128, -128, -128, -64⟩⟩],
    [(true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `A, C, Z`. -/
def wideACZ : Cell := ⟨false, 128, .A, .C, .Z, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-64, -64, -34, 64, -34, -34⟩, ⟨-64, -64, -26, 17, -61, -64⟩, ⟨-64, -64, -47, 28, -47, -47⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-64, 64, 64, -64, -64, -8⟩, ⟨-64, -4, 4, -64, -64, -64⟩, ⟨-64, -28, 27, -64, -64, -61⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-64, 21, 0, -64, 0, 0⟩, ⟨-64, -64, -64, -64, -16, 23⟩, ⟨-64, -64, 0, -64, 0, 0⟩⟩],
    [(false, true, true), (true, true, true)]⟩

/-- The triangle `A, H, Z`. -/
def wideAHZ : Cell := ⟨false, 128, .A, .H, .Z, [0, 1, 2, 3], [
    ⟨4, 0, 1, 2, 3, ⟨-825, 460, 320, -250, -320, 120⟩, ⟨-987, -15, -15, -501, -501, -15⟩, ⟨-502, 328, 510, 75, -320, 95⟩⟩],
    [(false, false, true), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `A, P, B`. -/
def wideAPB : Cell := ⟨false, 128, .A, .P, .B, [1, 2, 3, 6], [
    ⟨0, 1, 2, 3, 6, ⟨-17727625, -15536, -46413, 14464, -749578, 4464⟩, ⟨-23726566, -85865, 280801, 2016665, 995569, 148523⟩, ⟨-19398510, -7768, 46413, 18304, 1341349, -2232⟩⟩,
    ⟨1, 1, 2, 3, 6, ⟨-983966, -15766, -44093, 14234, 90506, 4234⟩, ⟨-1738184, -64979, -109072, 192616, 334177, -32489⟩, ⟨-3583120, -7883, -276160, 18649, 698523, -2117⟩⟩,
    ⟨2, 1, 2, 3, 6, ⟨9257167, -16070, -39451, 14818, -153164, 3930⟩, ⟨11498937, -53375, -16245, -879535, -1023417, 11603⟩, ⟨7110544, -8035, -155485, 18661, -554641, -1965⟩⟩,
    ⟨3, 1, 2, 3, 6, ⟨12501468, -46413, -53375, -41772, 299367, -9283⟩, ⟨15485855, -16245, -162447, -1369197, -909704, -39451⟩, ⟨10610119, -27848, -341139, -51055, -508228, 13924⟩⟩],
    [(false, true, false), (false, false, true), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `B, N, C`. -/
def wideBNC : Cell := ⟨false, 128, .B, .N, .C, [0, 1, 2, 3, 4, 6], [
    ⟨0, 0, 1, 2, 6, ⟨-24430, -14469, -24430, 10802, -24430, -3305⟩, ⟨1826, -7768, -13526, 7320, -2186, -7856⟩, ⟨-17058, -5714, -9912, -7858, -3748, 6340⟩⟩,
    ⟨1, 0, 1, 2, 6, ⟨-8332, -20887, -24430, 9537, -24430, -1832⟩, ⟨-11391, -7883, -22603, 6170, 8731, -6936⟩, ⟨-24351, -5484, -14675, -8548, 1590, 6915⟩⟩,
    ⟨2, 0, 1, 2, 6, ⟨-16139, -17582, 13575, 9752, -24430, 870⟩, ⟨14276, -8035, 8092, 8646, -19532, -9272⟩, ⟨-25523, -3737, 1594, -2689, -2153, -3647⟩⟩,
    ⟨3, 0, 1, 2, 6, ⟨-9913, -22138, 7670, 6997, -3805, -2972⟩, ⟨14420, -8011, 7816, 4890, -19640, -5912⟩, ⟨-29093, 3545, 10567, -543, -4900, -10274⟩⟩,
    ⟨0, 0, 1, 2, 3, ⟨8320, -1693, 11106, -12406, 7962, -6071⟩, ⟨-5450, -8409, 14534, -10553, -8816, 8823⟩, ⟨-12315, -6181, 3298, -3607, 6198, -2172⟩⟩,
    ⟨1, 0, 1, 2, 3, ⟨3877, 3307, 14141, -8994, 9996, -8732⟩, ⟨-9736, -6968, 10241, -10032, -2162, 10149⟩, ⟨-3074, -3820, 8812, -1685, 3587, -1008⟩⟩,
    ⟨2, 0, 1, 2, 3, ⟨-2260, 6928, 16229, -7006, 18853, -4093⟩, ⟨-10061, -4842, 8290, -9122, 2766, 12567⟩, ⟨-10674, 2755, 1503, 758, 13428, 988⟩⟩,
    ⟨3, 0, 1, 2, 3, ⟨23416, 7399, 19414, -4173, 2153, -4778⟩, ⟨-1281, -17527, 12682, -18219, -30436, -4217⟩, ⟨1035, -3021, -8165, 974, 22486, 17745⟩⟩,
    ⟨0, 0, 1, 2, 4, ⟨2142, 12678, 7678, -3130, 16426, 12142⟩, ⟨-3001, 8409, -32633, -4535, 17091, -3735⟩, ⟨8857, 21537, 13600, 10035, 18688, 15028⟩⟩,
    ⟨1, 0, 1, 2, 4, ⟨1835, 12601, 7601, -6772, 14739, 11835⟩, ⟨-444, 6968, -34209, -4021, 14236, -6096⟩, ⟨4426, 18256, 11976, 7653, 16029, 12944⟩⟩,
    ⟨2, 0, 1, 2, 4, ⟨1731, 12357, 7801, -8620, 13477, 11731⟩, ⟨3846, 4842, -33765, -7559, 8079, -5886⟩, ⟨4439, 14017, 10482, 4602, 13167, 11508⟩⟩,
    ⟨3, 0, 1, 2, 4, ⟨-945, 10077, 5360, -12698, 10706, 9338⟩, ⟨9193, 17527, -23166, 5318, 26722, 7118⟩, ⟨-3205, 11905, 6295, -46, 9196, 6751⟩⟩,
    ⟨0, 0, 1, 3, 6, ⟨24430, -1246, 17953, -19724, 24430, -9646⟩, ⟨6754, -15088, -23366, 13568, -29238, -8480⟩, ⟨24, -8660, 24430, 19026, -3650, -710⟩⟩,
    ⟨1, 0, 1, 3, 6, ⟨6096, 7220, 7855, -13169, 24430, -17422⟩, ⟨1709, -14053, -23546, 10808, -26108, -6755⟩, ⟨-24430, -8171, 24430, 18346, 3292, 1652⟩⟩,
    ⟨2, 0, 1, 3, 6, ⟨24430, 7266, -22229, -13385, 18340, -17000⟩, ⟨-4444, -13129, -24037, 10712, -22324, -7583⟩, ⟨-24430, -2469, 2266, 22647, -18722, 495⟩⟩,
    ⟨3, 0, 1, 3, 6, ⟨24430, 7971, -24430, -7288, -14398, -17688⟩, ⟨-13657, -12901, -25734, 11132, -17604, -8514⟩, ⟨-24430, -24430, -21979, 6030, 1121, 24430⟩⟩],
    [(true, true, true)]⟩

/-- The view `H`. -/
def wideH : Cell := ⟨true, 160, .H, .o, .o, [0, 1, 2, 3], [
    ⟨4, 0, 1, 2, 3, ⟨-8551, -6260, -6388, -6040, -6104, -8584⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨7050, 4876, 4876, 7050, 7050, 9224⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨0, -4348, -4348, 0, 0, 4348⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-3432, 1316, 1316, 1716, 1716, -3032⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false)]⟩

/-- The triangle `H, W, U`. -/
def wideHWU : Cell := ⟨true, 160, .H, .W, .U, [0, 1, 2, 3, 4], [
    ⟨4, 0, 1, 2, 3, ⟨-8551, -6260, -6388, -6040, -6104, -8584⟩, ⟨2264, 14316, 16384, 12664, -16384, -3988⟩, ⟨-8813, -6516, -4944, -6996, -7956, -9032⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨7050, 4876, 4876, 7050, 7050, 9224⟩, ⟨7908, -10022, -14834, -6088, 8444, -584⟩, ⟨6747, 6650, 4781, 6042, 7911, 8008⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨0, -4348, -4348, 0, 0, 4348⟩, ⟨-10120, -1716, 7604, -4860, 5260, 1716⟩, ⟨-306, -500, -4238, -1716, 2022, 2216⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-3432, 1316, 1316, 1716, 1716, -3032⟩, ⟨-17556, -6560, -5760, -6200, -16720, -8276⟩, ⟨-1104, 1108, 3436, 1716, -612, -2824⟩⟩],
    [(false, false, true), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `H, Z, W`. -/
def wideHZW : Cell := ⟨true, 160, .H, .Z, .W, [0, 1, 2, 3, 4], [
    ⟨0, 0, 1, 2, 3, ⟨-93958783, -129012735, -93958783, -73420223, -93958783, -73420223⟩, ⟨-143725072, -49259676, -145957896, -102462950, -157142476, -103579362⟩, ⟨-62040, 27492814, 74528898, -73597932, -268472778, -87252492⟩⟩,
    ⟨1, 0, 1, 2, 3, ⟨-94000844, -130511156, -94000844, -72608984, -94000844, -72608984⟩, ⟨-144754698, -46402748, -147156544, -101797354, -158767673, -102998277⟩, ⟨31903041, 161457499, 166462436, -8184853, -220686050, -37129494⟩⟩,
    ⟨2, 0, 1, 2, 3, ⟨-105310481, -129884288, -93707352, -78178518, -101581838, -72676310⟩, ⟨-150889195, -54365971, -155642917, -110157277, -167495518, -110996322⟩, ⟨-227692247, 114829352, 159032973, -107586289, -178932071, 7023314⟩⟩,
    ⟨3, 0, 1, 2, 3, ⟨-94047297, -132178601, -94047297, -71705677, -94047297, -71705677⟩, ⟨-146237926, -43334470, -148376696, -101280925, -160688195, -102350310⟩, ⟨164982381, 224667937, 150833122, 93269791, -154878930, 8115576⟩⟩,
    ⟨0, 0, 1, 2, 4, ⟨57062931, 163641883, 57062931, 102519371, 57062931, 102519371⟩, ⟨125787617, 14518269, 119238529, 71982021, 122513073, 68707477⟩, ⟨189542280, 62876804, -101561992, 36710426, 43981654, -41770302⟩⟩,
    ⟨1, 0, 1, 2, 4, ⟨56098311, 164133623, 56098311, 100701451, 56098311, 100701451⟩, ⟨127210777, 11578789, 120389599, 71344151, 123800188, 67933562⟩, ⟨97655355, -31253032, -195306627, -57666200, -42784913, -134289218⟩⟩,
    ⟨2, 0, 1, 2, 4, ⟨59779012, 168931616, 58728508, 105780672, 59253760, 105255420⟩, ⟨133597215, 16927777, 126416405, 77184487, 130006810, 73594082⟩, ⟨99048515, -16716707, -196368875, -50566616, -25429848, -128320414⟩⟩,
    ⟨3, 0, 1, 2, 4, ⟨57105410, 166761714, 57105410, 100758790, 57105410, 100758790⟩, ⟨129359149, 8871353, 122235123, 71198507, 125797136, 67636494⟩, ⟨128408001, -18219196, -166621693, -39214507, -31085246, -113769813⟩⟩,
    ⟨0, 0, 2, 3, 4, ⟨-68730000, 74320000, -68730000, 63260000, -68730000, 63260000⟩, ⟨-54970000, -67495000, -54970000, -63365000, -54970000, -63365000⟩, ⟨22053750, 140605000, -139486250, 41002500, -58716250, -39767500⟩⟩,
    ⟨1, 0, 2, 3, 4, ⟨-68730000, 74320000, -68730000, 63260000, -68730000, 63260000⟩, ⟨-54970000, -67495000, -54970000, -63365000, -54970000, -63365000⟩, ⟨22053750, 140605000, -139486250, 41002500, -58716250, -39767500⟩⟩,
    ⟨2, 0, 2, 3, 4, ⟨-68730000, 74320000, -68730000, 63260000, -68730000, 63260000⟩, ⟨-54970000, -67495000, -54970000, -63365000, -54970000, -63365000⟩, ⟨22053750, 140605000, -139486250, 41002500, -58716250, -39767500⟩⟩,
    ⟨3, 0, 2, 3, 4, ⟨-68730000, 74320000, -68730000, 63260000, -68730000, 63260000⟩, ⟨-54970000, -67495000, -54970000, -63365000, -54970000, -63365000⟩, ⟨16361205, 129219910, -145178795, 41002500, -64408795, -39767500⟩⟩],
    [(true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `M, K, Z`. -/
def wideMKZ : Cell := ⟨false, 128, .M, .K, .Z, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-64, -64, -64, 64, -64, -64⟩, ⟨-64, 64, -64, 32, -64, -64⟩, ⟨-64, -64, -64, 64, -64, -64⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-18, -18, -64, -64, -64, -64⟩, ⟨64, 12, 64, -64, 64, -64⟩, ⟨-64, -64, 15, -64, -13, -64⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-64, -64, -64, -64, -64, -62⟩, ⟨64, -43, 64, -64, 0, -128⟩, ⟨-64, -50, 47, -64, 0, -76⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨64, 71, 83, -64, 19, -64⟩, ⟨64, 23, 128, -64, 64, -64⟩, ⟨64, 64, 76, -64, 29, -47⟩⟩],
    [(true, true, false), (true, false, true), (true, true, true)]⟩

/-- The triangle `M, Z, C`. -/
def wideMZC : Cell := ⟨false, 128, .M, .Z, .C, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨122, 122, -148, 26, -37, -37⟩, ⟨-128, -128, -128, 128, -128, -128⟩, ⟨-39, 35, -74, 76, -37, 0⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-20, -20, 0, -128, -37, -37⟩, ⟨-128, 22, 16, -128, -44, -128⟩, ⟨91, 17, 0, -128, 0, -37⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-128, 128, -128, 16, -128, -46⟩, ⟨-128, 48, 82, -128, 0, -114⟩, ⟨-128, -128, -10, -128, -128, -66⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨128, 478, 54, -128, -74, -128⟩, ⟨128, 128, 114, -128, 32, -82⟩, ⟨54, 478, 128, -128, -74, -128⟩⟩],
    [(true, true, true)]⟩

/-- The view `C`. -/
def wideC : Cell := ⟨false, 128, .C, .o, .o, [0, 1, 3, 6], [
    ⟨4, 0, 1, 3, 6, ⟨-74146, -85942, 36237, 18627, -74804, -42215⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨0, -66250, -66250, 0, 0, 66250⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false)]⟩

/-- The triangle `N, M, C`. -/
def wideNMC : Cell := ⟨false, 128, .N, .M, .C, [0, 1, 3, 4, 6], [
    ⟨4, 0, 1, 3, 6, ⟨74146, 0, 74146, 74146, -74146, -74146⟩, ⟨74146, -74146, 74146, -74146, -74146, -3476⟩, ⟨-74146, -85942, 36237, 18627, -74804, -42215⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨-74146, -74146, -13902, -22012, -74146, 74146⟩, ⟨74146, -74146, -52134, 45182, -4634, -74146⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨185364, 0, -37072, 59085, -74146, -59085⟩, ⟨74146, -74146, 11585, 74146, -49817, 74146⟩, ⟨0, -66250, -66250, 0, 0, 66250⟩⟩,
    ⟨4, 1, 3, 4, 6, ⟨-74146, -74146, -74146, 9268, -74146, 74146⟩, ⟨-74146, -74146, 72987, 2317, -74146, -70670⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(false, true, false), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `N, R, M`. -/
def wideNRM : Cell := ⟨false, 128, .N, .R, .M, [0, 1, 3, 4, 6], [
    ⟨4, 0, 1, 3, 6, ⟨-34, 0, 64, 64, -15, -64⟩, ⟨-64, -64, -64, 63, -64, -64⟩, ⟨-64, -64, -61, -61, -35, -60⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨-64, -23, -64, 49, -64, -52⟩, ⟨-64, -64, -64, 5, -64, -64⟩, ⟨-64, -64, 64, 64, -61, -64⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨158, 0, -64, -9, -47, 9⟩, ⟨64, -39, -64, -64, -62, 11⟩, ⟨-64, -64, -64, -64, -21, 37⟩⟩],
    [(false, true, false), (true, true, false), (false, true, true), (true, true, true)]⟩

/-- The triangle `O, H, U`. -/
def wideOHU : Cell := ⟨false, 128, .O, .H, .U, [0, 1, 2, 3, 4, 5], [
    ⟨4, 0, 1, 2, 3, ⟨-64, -58, -18, -64, -58, -64⟩, ⟨-84, -2, -32, -32, -47, -64⟩, ⟨-128, 64, -27, -64, -64, -64⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨-64, 41, 76, -29, -64, 41⟩, ⟨1, -64, -64, -102, -102, -64⟩, ⟨55, -64, -64, -37, -64, -26⟩⟩,
    ⟨4, 0, 1, 2, 5, ⟨-10, -10, -37, -64, -37, -37⟩, ⟨-140, -64, -64, -102, -102, -64⟩, ⟨-64, -64, 12, -64, -26, -26⟩⟩,
    ⟨4, 0, 1, 3, 5, ⟨-32, 32, -64, -32, 64, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 1, 4, 5, ⟨64, 0, 64, 0, -64, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false), (true, true, false), (true, false, true), (true, true, true)]⟩

/-- The triangle `P, N, B`. -/
def widePNB : Cell := ⟨false, 128, .P, .N, .B, [1, 2, 3, 4, 6], [
    ⟨0, 1, 2, 4, 6, ⟨-24331, -26985, -7154, -6294, 6060, -551⟩, ⟨-27407, 6250, -27407, 10000, -27407, -1250⟩, ⟨15351, 6250, -25232, 8036, -12550, 4018⟩⟩,
    ⟨1, 1, 2, 4, 6, ⟨214, -34953, -15944, 10162, 2444, -1564⟩, ⟨-27407, 6250, -27407, 10000, -27407, -1250⟩, ⟨-20486, 6250, -32746, 8266, -21844, 4133⟩⟩,
    ⟨2, 1, 2, 4, 6, ⟨-8904, -34187, -8606, -1718, 8384, 3557⟩, ⟨-27407, 6805, -27407, 10000, -27407, -473⟩, ⟨-1474, 6805, -28909, 7904, -25516, 4840⟩⟩,
    ⟨3, 1, 2, 4, 6, ⟨-16647, -30545, -18204, -2438, -17336, 27671⟩, ⟨-27407, 4095, -27407, 16608, -27407, -925⟩, ⟨-38978, -12798, -18929, -5725, -29046, 13738⟩⟩,
    ⟨0, 2, 3, 4, 6, ⟨16300, -7142, 26238, 4401, 1234, -2329⟩, ⟨21153, 10982, 16551, 1428, -17513, -20714⟩, ⟨19197, 3482, 14860, -446, 14240, -5714⟩⟩,
    ⟨1, 2, 3, 4, 6, ⟨32371, -6452, 21355, 18636, -6062, -1729⟩, ⟨3316, 10867, 31604, 968, -16351, -20484⟩, ⟨-11235, 3367, 9531, -101, 8396, -5484⟩⟩,
    ⟨2, 2, 3, 4, 6, ⟨39274, -5207, 19203, -1534, -5763, -7461⟩, ⟨16173, 11270, -7860, 360, -2852, -20291⟩, ⟨16586, 3548, 3380, -1310, -3925, -4847⟩⟩,
    ⟨3, 2, 3, 4, 6, ⟨34438, 16328, 15158, -13358, -7647, 12499⟩, ⟨-19223, 10739, -11851, -29266, 16390, 9494⟩, ⟨20271, 6484, 26033, -37386, 20250, -21658⟩⟩,
    ⟨0, 1, 2, 3, 4, ⟨-4500, -10178, -25094, -8007, -12690, -15813⟩, ⟨1153, -1518, 14051, -8572, -17513, -8214⟩, ⟨-1875, -4018, 4860, -5982, -1028, -10982⟩⟩,
    ⟨1, 1, 2, 3, 4, ⟨19043, -9718, -28709, 3816, -16306, -12111⟩, ⟨-16684, -1633, 29104, -9032, -16351, -7984⟩, ⟨-32767, -4133, -469, -5867, -6987, -10867⟩⟩,
    ⟨2, 1, 2, 3, 4, ⟨19392, -8777, -37175, -17764, -20467, -15077⟩, ⟨-3827, -1230, -10360, -9640, -2852, -7791⟩, ⟨-4666, -3952, -6620, -6936, -19460, -10382⟩⟩,
    ⟨3, 1, 2, 3, 4, ⟨697, -4025, -46335, -9708, -24483, 6906⟩, ⟨21077, -1761, -17689, -6970, -12091, -10302⟩, ⟨-11109, -10171, -10723, -43878, -18401, -14747⟩⟩,
    ⟨0, 1, 3, 4, 6, ⟨2780, -21630, -37946, -1255, -35704, 15817⟩, ⟨-4822, 4018, -24436, -11428, -29210, -14286⟩, ⟨-13841, -3482, -27184, -12946, -28350, -3482⟩⟩,
    ⟨1, 1, 3, 4, 6, ⟨-22487, -18182, -33184, -11239, -33008, 10738⟩, ⟨-13004, 4133, -24874, -10968, -24670, -14516⟩, ⟨15671, -3367, -23925, -12601, -24806, -3367⟩⟩,
    ⟨2, 1, 3, 4, 6, ⟨-12620, -15229, -24536, 277, -26067, 3894⟩, ⟨-24353, 3730, -26528, -10360, -18364, -14709⟩, ⟨-11590, -3548, -20510, -11812, -11529, -3548⟩⟩,
    ⟨3, 1, 3, 4, 6, ⟨18936, -12838, -15775, -17143, -22617, -19822⟩, ⟨-27407, -27407, -13428, -27407, -27407, -27407⟩, ⟨13782, 11343, -10062, 4617, -18785, -19478⟩⟩],
    [(true, true, false), (false, true, true), (true, true, true)]⟩

/-- The view `Q`. -/
def wideQ : Cell := ⟨false, 128, .Q, .o, .o, [1, 2, 4, 5, 6], [
    ⟨4, 1, 2, 4, 6, ⟨-64, -64, -3, -11, -14, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 2, 5, 6, ⟨38, 0, -52, 0, 7, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 3, 5, 6, ⟨-22, 0, -14, 4, 18, -4⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 2, 3, 4, 6, ⟨78, 25, 11, -46, -32, 21⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false)]⟩

/-- The triangle `P, Q, N`. -/
def widePQN : Cell := ⟨false, 128, .P, .Q, .N, [1, 2, 3, 4, 5, 6], [
    ⟨4, 1, 2, 4, 6, ⟨-64, -56, 2, 5, -53, 2⟩, ⟨-64, -64, -3, -11, -14, 0⟩, ⟨-2, -57, -43, 27, -64, -64⟩⟩,
    ⟨4, 1, 2, 5, 6, ⟨-12, 0, -12, 0, 12, 0⟩, ⟨38, 0, -52, 0, 7, 0⟩, ⟨-22, 0, -22, 0, 22, 0⟩⟩,
    ⟨4, 1, 3, 5, 6, ⟨-8, 0, -8, 0, 8, 0⟩, ⟨-22, 0, -14, 4, 18, -4⟩, ⟨-37, 0, -37, 0, 37, 0⟩⟩,
    ⟨4, 2, 3, 4, 6, ⟨37, 37, 0, -37, 0, 0⟩, ⟨78, 25, 11, -46, -32, 21⟩, ⟨5, 0, 69, 32, -37, -32⟩⟩],
    [(true, true, false), (true, true, true)]⟩

/-- The triangle `P, Q, N`. -/
def widePQN2 : Cell := ⟨false, 128, .P, .Q, .N, [1, 2, 4, 6], [
    ⟨4, 1, 2, 4, 6, ⟨0, 0, 0, 0, 0, 0⟩, ⟨-256, -260, -13, -9, -256, -13⟩, ⟨-256, -44, 11, -49, -104, 11⟩⟩],
    [(false, true, true)]⟩

/-- The triangle `W, K, U`. -/
def wideWKU : Cell := ⟨true, 160, .W, .K, .U, [0, 1, 2, 3, 4], [
    ⟨4, 0, 1, 2, 3, ⟨-318, 148, 512, -38, -434, -512⟩, ⟨-86, -248, -50, 18, 328, -482⟩, ⟨-701, 356, -204, -230, -510, -154⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨402, -512, 332, -294, -512, 216⟩, ⟨-350, 14, 80, 192, -210, 512⟩, ⟨122, -1204, -58, -422, -512, -512⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨-1174, -512, 1514, 512, 170, -192⟩, ⟨-342, -512, 340, 478, -112, 486⟩, ⟨-312, -652, -312, 28, -312, 28⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-512, -512, -512, 512, -512, 512⟩, ⟨-194, -512, -512, 512, 512, -290⟩, ⟨-512, -512, -512, -512, -512, -512⟩⟩],
    [(true, false, false), (false, true, false), (true, true, false), (false, true, true), (true, true, true)]⟩

/-! ### The calculations -/

theorem wideABC_ok : wideABC.ok simplex1 = true := by decide +kernel
theorem wideACZ_ok : wideACZ.ok simplex1 = true := by decide +kernel
theorem wideAHZ_ok : wideAHZ.ok simplex1 = true := by decide +kernel
theorem wideAPB_ok : wideAPB.ok simplex1 = true := by decide +kernel
theorem wideBNC_ok : wideBNC.ok simplex1 = true := by decide +kernel
theorem wideH_ok : wideH.ok simplex1 = true := by decide +kernel
theorem wideHWU_ok : wideHWU.ok simplex1 = true := by decide +kernel
theorem wideHZW_ok : wideHZW.ok simplex1 = true := by decide +kernel
theorem wideMKZ_ok : wideMKZ.ok simplex1 = true := by decide +kernel
theorem wideMZC_ok : wideMZC.ok simplex1 = true := by decide +kernel
theorem wideC_ok : wideC.ok simplex1 = true := by decide +kernel
theorem wideNMC_ok : wideNMC.ok simplex1 = true := by decide +kernel
theorem wideNRM_ok : wideNRM.ok simplex1 = true := by decide +kernel
theorem wideOHU_ok : wideOHU.ok simplex1 = true := by decide +kernel
theorem widePNB_ok : widePNB.ok simplex1 = true := by decide +kernel
theorem wideQ_ok : wideQ.ok simplex1 = true := by decide +kernel
theorem widePQN_ok : widePQN.ok simplex1 = true := by decide +kernel
theorem widePQN2_ok : widePQN2.ok simplex1 = true := by decide +kernel
theorem wideWKU_ok : wideWKU.ok simplex1 = true := by decide +kernel

/-! ### The parameters -/

variable {x z g : ℝ}

theorem InT1.good (h : InT1 x z g) : simplex1.Good x z g := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, hx, hz, hg⟩ := h
  refine ⟨⟨a, b, c, d, ?_, ha, hb, hc, hd, hs, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [simplex1]) <;> (try push_cast) <;> linarith

theorem InT1.tight (h : InT1 x z g) : 14 * z < 9 * (2 * x - 1) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, hx, hz, hg⟩ := h
  linarith

/-- The four faces of the tetrahedron. -/
theorem inT1_iff : InT1 x z g ↔ 206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧
    1 / 2 < x - z ∧ g < 0 := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hs, hx, hz, hg⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(193858679 - 206590000 * x - 107540000 * z - 142080000 * g) / 3612495, 2 * (20871250 * x + 31483750 * z + 44955000 * g - 24927489) / 1204165,
      1250 * (2 * x - 2 * z - 1) / 111, -10000 * g / 283, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The other diagonal -/

/-- The parts of the cone over `H, Z, W, U` that touch the diagonal `Z U`, from the two cones on the sides of the diagonal `H W`. -/
theorem flip_diagonal {G : (Fin 3 → ℝ) → Prop} {H Z W U : Fin 3 → ℝ} (hz : 0 < z) (h : 1 / 2 < x - z) (hW : 14 * z < 9 * (2 * x - 1))
    (eH : H = ![2 * x - 1 - z, z, z]) (eZ : Z = ![2 * x - 1, z, 0]) (eW : W = ![14, 9, 0]) (eU : U = ![2 * x - 1, 2 * x - 1, 2 * z])
    (oH : On1 G H) (oZ : On1 G Z) (oW : On1 G W) (oU : On1 G U) (HZ : On2 G H Z) (ZW : On2 G Z W) (HW : On2 G H W) (HZW : On3 G H Z W)
    (WU : On2 G W U) (HU : On2 G H U) (HWU : On3 G H W U) : On2 G Z U ∧ On3 G H Z U ∧ On3 G Z W U := by
  have p1 : 0 < 2 * x - 1 - 2 * z := by linarith
  have p2 : 0 < 9 * (2 * x - 1) - 14 * z := sub_pos.2 hW
  have p3 : 0 < (2 * x - 1 - 2 * z) * (2 * x - 1 + z) := mul_pos p1 (by linarith)
  have f1 : ∀ u, G u → (0 < u 1 → G u) := fun _ hu _ => hu
  have h0 : 0 < (0 : Fin 3 → ℝ) 1 → G 0 := fun h => absurd h (lt_irrefl _)
  have T1 := tri_of_on (G := fun u => 0 < u 1 → G u) h0 (oH.mono f1) (oZ.mono f1) (oW.mono f1) (HZ.mono f1) (ZW.mono f1) (HW.mono f1) (HZW.mono f1)
  have T2 := tri_of_on (G := fun u => 0 < u 1 → G u) h0 (oH.mono f1) (oW.mono f1) (oU.mono f1) (HW.mono f1) (WU.mono f1) (HU.mono f1) (HWU.mono f1)
  obtain ⟨F1, F2⟩ := Tri.flip (mul_pos (by norm_num : (0 : ℝ) < 23) p1) p2 (mul_pos two_pos p2) p3
    (by subst eH eZ eW eU; ext i; fin_cases i <;> simp <;> ring) T1.swap.rot.rot.swap.rot.rot.swap T2.rot.rot
  have yH : 0 < H 1 := by subst eH; simpa using hz
  have yZ : 0 < Z 1 := by subst eZ; simpa using hz
  have yW : 0 < W 1 := by subst eW; simp
  have yU : 0 < U 1 := by subst eU; simp; linarith
  refine ⟨fun l m hl hm => ?_, fun l m n hl hm hn => ?_, fun l m n hl hm hn => ?_⟩
  · have := F1 l m 0 hl.le hm.le le_rfl
    rw [zero_smul, add_zero] at this
    exact this (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity)
  · have := F1 m n l hm.le hn.le hl.le (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity)
    convert this using 1; module
  · have := F2 l n m hl.le hn.le hm.le (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity)
    convert this using 1; module

/-- **Forces at all views, for the second tetrahedron.** -/
theorem systems1 (h : InT1 x z g) : SystemsAt (Loaded x z g) x z := by
  have hW := h.tight
  replace h := h.good
  obtain ⟨ZU, HZU, ZWU⟩ := flip_diagonal (G := Loaded x z g) (by linarith [h.2.1.z0]) h.2.2 hW (atH x z).symm (atZ x z).symm (atW x z).symm (atU x z).symm
    (on0c (C := wideH) wideH_ok (by decide) h :) (on2c (C := wideAHZ) wideAHZ_ok (by decide) h :) (on0c (C := wideWKU) wideWKU_ok (by decide) h :) (on2c (C := wideHWU) wideHWU_ok (by decide) h :)
    (on12 (C := wideAHZ) wideAHZ_ok (by decide) h :) (on12 (C := wideHZW) wideHZW_ok (by decide) h :) (on02 (C := wideHZW) wideHZW_ok (by decide) h :)
    (on3 (C := wideHZW) wideHZW_ok (by decide) h :) (on12 (C := wideHWU) wideHWU_ok (by decide) h :) (on02 (C := wideHWU) wideHWU_ok (by decide) h :) (on3 (C := wideHWU) wideHWU_ok (by decide) h :)
  rw [SystemsAt, atO x z, atA x z, atK x z, atN x z, atQ x z, atR x z, atW x z, atZ x z, atH x z, atU x z, atC x z, atB x z, atM x z, atP x z]
  exact {
    ABC := ⟨(on02 (C := wideABC) wideABC_ok (by decide) h :), (on12 (C := wideABC) wideABC_ok (by decide) h :), (on3 (C := wideABC) wideABC_ok (by decide) h :)⟩
    ACZ := ⟨(on12 (C := wideACZ) wideACZ_ok (by decide) h :), (on3 (C := wideACZ) wideACZ_ok (by decide) h :)⟩
    AHZ := ⟨(on0c (C := wideH) wideH_ok (by decide) h :), (on2c (C := wideAHZ) wideAHZ_ok (by decide) h :), (on01 (C := wideAHZ) wideAHZ_ok (by decide) h :), (on02 (C := wideAHZ) wideAHZ_ok (by decide) h :), (on12 (C := wideAHZ) wideAHZ_ok (by decide) h :), (on3 (C := wideAHZ) wideAHZ_ok (by decide) h :)⟩
    APB := ⟨(on1c (C := wideAPB) wideAPB_ok (by decide) h :), (on2c (C := wideAPB) wideAPB_ok (by decide) h :), (on01 (C := wideAPB) wideAPB_ok (by decide) h :), (on02 (C := wideAPB) wideAPB_ok (by decide) h :), (on12 (C := wideAPB) wideAPB_ok (by decide) h :), (on3 (C := wideAPB) wideAPB_ok (by decide) h :)⟩
    BNC := (on3 (C := wideBNC) wideBNC_ok (by decide) h :)
    HZU := ⟨(on2c (C := wideHWU) wideHWU_ok (by decide) h :), (on02 (C := wideHWU) wideHWU_ok (by decide) h :), ZU, HZU⟩
    MKZ := ⟨(on01 (C := wideMKZ) wideMKZ_ok (by decide) h :), (on02 (C := wideMKZ) wideMKZ_ok (by decide) h :), (on3 (C := wideMKZ) wideMKZ_ok (by decide) h :)⟩
    MZC := (on3 (C := wideMZC) wideMZC_ok (by decide) h :)
    NMC := ⟨(on1c (C := wideNMC) wideNMC_ok (by decide) h :), (on0c (C := wideC) wideC_ok (by decide) h :), (on01 (C := wideNMC) wideNMC_ok (by decide) h :), (on02 (C := wideNMC) wideNMC_ok (by decide) h :), (on12 (C := wideNMC) wideNMC_ok (by decide) h :), (on3 (C := wideNMC) wideNMC_ok (by decide) h :)⟩
    NRM := ⟨(on1c (C := wideNRM) wideNRM_ok (by decide) h :), (on01 (C := wideNRM) wideNRM_ok (by decide) h :), (on12 (C := wideNRM) wideNRM_ok (by decide) h :), (on3 (C := wideNRM) wideNRM_ok (by decide) h :)⟩
    OHU := ⟨(on0c (C := wideOHU) wideOHU_ok (by decide) h :), (on01 (C := wideOHU) wideOHU_ok (by decide) h :), (on02 (C := wideOHU) wideOHU_ok (by decide) h :), (on3 (C := wideOHU) wideOHU_ok (by decide) h :)⟩
    PNB := ⟨(on01 (C := widePNB) widePNB_ok (by decide) h :), (on12 (C := widePNB) widePNB_ok (by decide) h :), (on3 (C := widePNB) widePNB_ok (by decide) h :)⟩
    PQN := ⟨(on0c (C := wideQ) wideQ_ok (by decide) h :), (on01 (C := widePQN) widePQN_ok (by decide) h :), (on3 (C := widePQN) widePQN_ok (by decide) h :)⟩
    QN := (on12 (C := widePQN2) widePQN2_ok (by decide) h :)
    WKU := ⟨(on0c (C := wideWKU) wideWKU_ok (by decide) h :), (on1c (C := wideWKU) wideWKU_ok (by decide) h :), (on01 (C := wideWKU) wideWKU_ok (by decide) h :), (on12 (C := wideWKU) wideWKU_ok (by decide) h :), (on3 (C := wideWKU) wideWKU_ok (by decide) h :)⟩
    ZWU := ⟨(on12 (C := wideHZW) wideHZW_ok (by decide) h :), (on12 (C := wideHWU) wideHWU_ok (by decide) h :), ZWU⟩ }

end ThreefoldRigid
