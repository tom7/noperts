module

public import MinimalityExtra.ThreefoldForceCheck
import Mathlib.Tactic

/-!
# Forces for the views of a solid with a three-fold axis

`ThreefoldRigid.systems`: for all parameters in the interior of the tetrahedron `InT0` there are forces in balance (`Loaded`) at each view of 55 open cones.
The 18 systems of forces are data. Each passes the test `Cell.ok` of `MinimalityExtra.ThreefoldForceCheck`, by a calculation in the kernel.
-/

@[expose] public section

namespace ThreefoldRigid

/-! ### The data -/

/-- The tetrahedron `InT0`. -/
def simplex0 : Simplex := ⟨1000, ⟨777, 788, 803, 800⟩, ⟨276, 286, 258, 299⟩, ⟨-1, -1, -1, -28⟩⟩

/-- The triangle `A, B, C`. -/
def cellABC : Cell := ⟨false, 128, .A, .B, .C, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-512, -980, 512, 512, 316, 44⟩, ⟨-512, -207, -120, 322, 512, 207⟩, ⟨-74, -512, -512, -512, -512, -512⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-512, 980, 512, -512, -22, -44⟩, ⟨-460, 207, -512, -322, -512, -207⟩, ⟨-512, -512, -512, -512, -512, -512⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-512, 1448, -212, -512, -512, -512⟩, ⟨-512, -98, -512, -322, -512, 98⟩, ⟨-512, -412, -512, -64, -278, 458⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨-512, -512, -44, 512, -512, -424⟩, ⟨-512, -512, 512, 322, -22, 512⟩, ⟨-512, -268, -140, -512, -512, 182⟩⟩],
    [(true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `A, C, Z`. -/
def cellACZ : Cell := ⟨false, 128, .A, .C, .Z, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-4, -4, -2, 4, -2, -2⟩, ⟨-4, -4, -4, 0, -4, -4⟩, ⟨-4, -4, -3, 2, -3, -3⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨-4, 4, 4, -4, 0, -1⟩, ⟨-4, -4, 0, -4, -4, -4⟩, ⟨-4, -4, 2, -4, -4, -4⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-4, 1, 0, -4, 0, 0⟩, ⟨-4, -4, -1, 2, -2, 0⟩, ⟨-4, -4, 0, -2, 0, 0⟩⟩],
    [(false, true, true), (true, true, true)]⟩

/-- The triangle `A, H, Z`. -/
def cellAHZ : Cell := ⟨false, 128, .A, .H, .Z, [0, 1, 2, 3], [
    ⟨4, 0, 1, 2, 3, ⟨-2048, 3, 3, -2048, -2048, 1⟩, ⟨-2048, 2048, 1942, -49, -103, 1803⟩, ⟨-2048, 895, 2048, -151, -2048, -3⟩⟩],
    [(false, true, false), (false, false, true), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `A, P, B`. -/
def cellAPB : Cell := ⟨false, 128, .A, .P, .B, [1, 2, 3, 6], [
    ⟨4, 1, 2, 3, 6, ⟨-64, -16, -64, 15, -64, 4⟩, ⟨-64, -64, -64, -64, -64, -7⟩, ⟨-64, -3, -64, 18, -64, -3⟩⟩],
    [(false, true, false), (false, false, true), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `B, N, C`. -/
def cellBNC : Cell := ⟨true, 128, .B, .N, .C, [0, 1, 2, 3, 4, 6], [
    ⟨4, 0, 1, 2, 6, ⟨1131, 0, 21114, -8364, 6219, 8364⟩, ⟨-12282, 0, -12294, 3, 12288, -3⟩, ⟨-12285, 0, -12288, -3, 12288, 12⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨42306, 17808, 11058, 30096, -12288, -2847⟩, ⟨19467, 14346, 27963, 14346, -3063, 2058⟩, ⟨42311, 17003, 27351, 24319, -12288, 11673⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨-17808, -17808, -17808, -21726, -8298, -5520⟩, ⟨-4116, -14346, -12612, -14346, -12288, -2058⟩, ⟨-17003, -17003, -2031, -24316, -13020, -11682⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-8379, 8367, -32418, 27345, 12288, -25065⟩, ⟨-20784, 24576, -14328, 12288, 12288, -33072⟩, ⟨-12288, 10305, 5325, 10872, 12288, 3741⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨-17844, -12288, -12288, -10650, 9510, 12288⟩, ⟨12288, -12288, -12288, -3792, 11412, 12288⟩, ⟨-5667, -2991, 12288, -12288, -10989, -9651⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨-12288, -3, 11142, -12288, 12288, 12288⟩, ⟨-5163, 12288, 7125, 0, 5163, -12288⟩, ⟨-6918, 12297, 5391, -3, 6906, -12288⟩⟩],
    [(true, true, true)]⟩

/-- The triangle `H, Z, U`. -/
def cellHZU : Cell := ⟨true, 128, .H, .Z, .U, [0, 1, 2, 3, 4], [
    ⟨4, 0, 1, 2, 3, ⟨-6291456, 6291456, 6291456, -4110450, 2331516, -6291456⟩, ⟨-3887544, 4378098, 3041682, -6291456, 6291456, 251310⟩, ⟨-1525854, 6291456, 6291456, -4186836, -355368, -6291456⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨12468789, 16741534, 17407665, 9726199, 6291456, 1326558⟩, ⟨13763145, 388143, 7068099, 4378029, -5730966, 6291456⟩, ⟨-1246560, -3094110, 6291456, -3175362, -4241022, -3706956⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨4498144, 15414976, 14375896, 1384306, -3113838, -15414976⟩, ⟨-478032, -5903313, -13868124, 2076459, 3183192, 5903313⟩, ⟨-1657110, -102372, 6291456, -1660200, -6291456, -6291456⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-3586296, -9123520, -12582912, 63452, 6291456, 6291456⟩, ⟨6291456, 1189548, 11633922, -1352580, -6291456, -3989886⟩, ⟨6291456, 1527972, -6291456, -506226, 4194276, 6225348⟩⟩],
    [(false, false, true), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `M, K, Z`. -/
def cellMKZ : Cell := ⟨false, 128, .M, .K, .Z, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨-4, -4, -4, 4, 0, 0⟩, ⟨-4, -2, -4, 2, -4, -4⟩, ⟨-4, -4, -4, 4, -4, -4⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨4, 4, 1, 3, -4, -4⟩, ⟨4, 4, 4, -4, 4, -4⟩, ⟨-4, 4, 4, -3, 4, -1⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-4, 4, -4, 4, -4, -3⟩, ⟨4, 1, 4, -4, 0, -8⟩, ⟨-4, 4, 4, -3, 0, -3⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨4, -9, -1, -4, 3, 4⟩, ⟨4, -4, 8, -3, 4, -4⟩, ⟨4, 3, 3, -4, -1, -4⟩⟩],
    [(true, true, false), (true, false, true), (true, true, true)]⟩

/-- The triangle `M, Z, C`. -/
def cellMZC : Cell := ⟨false, 128, .M, .Z, .C, [0, 1, 2, 3, 6], [
    ⟨4, 0, 1, 2, 6, ⟨3, 3, -4, 1, -1, -1⟩, ⟨-4, -4, -4, 4, -4, -4⟩, ⟨-2, 0, -2, 3, -1, 0⟩⟩,
    ⟨4, 0, 1, 2, 3, ⟨0, 0, 0, -4, -1, -1⟩, ⟨-4, -4, 2, -4, -1, -4⟩, ⟨3, 1, 0, -4, 0, -1⟩⟩,
    ⟨4, 0, 1, 3, 6, ⟨-4, 4, -4, 0, -4, -2⟩, ⟨-4, -4, 2, -3, 0, -2⟩, ⟨-4, -4, 0, -4, -4, -2⟩⟩,
    ⟨4, 0, 2, 3, 6, ⟨4, 14, 2, -4, -2, -4⟩, ⟨4, 4, 2, -4, 0, -2⟩, ⟨2, 14, 4, -4, -2, -4⟩⟩],
    [(true, true, true)]⟩

/-- The view `C`. -/
def cellC : Cell := ⟨false, 128, .C, .o, .o, [0, 1, 3, 6], [
    ⟨4, 0, 1, 3, 6, ⟨-22, -64, 30, 24, -64, -35⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨0, -54, -54, 0, 0, 54⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 3, 4, 6, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false)]⟩

/-- The triangle `N, M, C`. -/
def cellNMC : Cell := ⟨false, 128, .N, .M, .C, [0, 1, 3, 4, 6], [
    ⟨4, 0, 1, 3, 6, ⟨64, 0, 64, 61, -64, -61⟩, ⟨64, -64, -28, -64, -43, -36⟩, ⟨-22, -64, 30, 24, -64, -35⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨-64, -64, -41, -64, -64, 64⟩, ⟨64, -64, 64, 63, -23, -4⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨59, 0, -37, 62, -11, -62⟩, ⟨-64, -64, -64, -64, 33, 64⟩, ⟨0, -54, -54, 0, 0, 54⟩⟩,
    ⟨4, 1, 3, 4, 6, ⟨-64, -64, -41, 28, -64, 64⟩, ⟨-64, -64, 64, 17, -64, -55⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(false, true, false), (true, true, false), (true, false, true), (false, true, true), (true, true, true)]⟩

/-- The triangle `N, R, M`. -/
def cellNRM : Cell := ⟨false, 128, .N, .R, .M, [0, 1, 3, 4, 6], [
    ⟨4, 0, 1, 3, 6, ⟨-3, 0, 3, 4, 0, -4⟩, ⟨-4, -4, -4, 4, -4, -4⟩, ⟨-4, -4, 4, -4, -1, -4⟩⟩,
    ⟨4, 0, 1, 4, 6, ⟨-4, -1, -4, 4, -4, -4⟩, ⟨-4, -4, -4, -1, -4, -4⟩, ⟨-4, -4, -2, 1, -4, -4⟩⟩,
    ⟨4, 0, 3, 4, 6, ⟨8, 0, 0, 1, -4, -1⟩, ⟨-3, 0, -4, -4, 3, -4⟩, ⟨-3, -4, -4, -4, -4, 0⟩⟩],
    [(false, true, false), (true, true, false), (false, true, true), (true, true, true)]⟩

/-- The triangle `O, H, U`. -/
def cellOHU : Cell := ⟨false, 128, .O, .H, .U, [0, 1, 2, 3, 4, 5], [
    ⟨4, 0, 1, 2, 3, ⟨-131072, 11404, -131072, -131072, -131072, -131072⟩, ⟨-131072, 62892, -131072, 20100, -76884, -120932⟩, ⟨-55996, 131072, 131072, -131072, 131072, -131072⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨-131072, -131072, 24232, -106840, -131072, -131072⟩, ⟨-109578, -71042, -131072, -439884, -379854, -131072⟩, ⟨131072, -45868, -21764, -131072, -131072, 131072⟩⟩,
    ⟨4, 0, 1, 2, 5, ⟨-131072, -131072, -131072, -131072, -131072, -131072⟩, ⟨-311608, -131072, -131072, -221340, -221340, -131072⟩, ⟨-131072, -131072, 49464, -131072, -40804, -40804⟩⟩,
    ⟨4, 0, 1, 3, 5, ⟨98520, 295128, -65536, -98520, 131072, 131072⟩, ⟨191102, -132142, -72112, -71042, -131072, -72112⟩, ⟨191367, -131342, -203719, -202379, -131072, -540⟩⟩,
    ⟨4, 0, 1, 4, 5, ⟨65536, -131072, 65536, -65536, -131072, -131072⟩, ⟨-191102, 132142, 72112, 71042, 131072, 72112⟩, ⟨-191367, 131342, 203719, 202379, 131072, 540⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨-131072, -131072, -131072, -131072, 131072, -131072⟩, ⟨-131072, 192172, 72112, 11012, 131072, 72112⟩, ⟨-131072, 131072, -131072, 131072, 131072, -71572⟩⟩],
    [(true, false, false), (true, true, false), (true, false, true), (true, true, true)]⟩

/-- The triangle `P, N, B`. -/
def cellPNB : Cell := ⟨false, 128, .P, .N, .B, [1, 2, 3, 4, 6], [
    ⟨4, 1, 2, 4, 6, ⟨-2005, -166, -1685, -1196, -250, 110⟩, ⟨-750, -336, -2048, 46, -2048, -339⟩, ⟨-2991, -182, -2643, 524, -2040, -58⟩⟩,
    ⟨4, 2, 3, 4, 6, ⟨-2412, -308, -2968, -1966, -637, 2183⟩, ⟨1157, 0, -1975, -352, 409, 352⟩, ⟨-3825, -47, -2448, 568, -2427, 537⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-3214, 205, -895, -777, -250, 900⟩, ⟨912, 0, -2048, -894, 568, 894⟩, ⟨-2824, -15, -1853, 357, -2040, 732⟩⟩,
    ⟨4, 1, 3, 4, 6, ⟨1951, -1993, -388, 2048, 258, 1173⟩, ⟨2048, 519, 497, 1435, 588, -986⟩, ⟨2048, 208, 2048, 419, 2048, -137⟩⟩],
    [(true, true, false), (false, true, true), (true, true, true)]⟩

/-- The view `Q`. -/
def cellQ : Cell := ⟨false, 128, .Q, .o, .o, [1, 2, 4, 5, 6], [
    ⟨4, 1, 2, 4, 6, ⟨-4, -4, -1, 1, -1, -3⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 2, 5, 6, ⟨12, 0, -4, -3, -4, 3⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 1, 3, 5, 6, ⟨-9, 0, -1, 4, 5, -4⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
    ⟨4, 2, 3, 4, 6, ⟨7, 4, 3, -4, -3, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩],
    [(true, false, false)]⟩

/-- The triangle `P, Q, N`. -/
def cellPQN : Cell := ⟨false, 128, .P, .Q, .N, [1, 2, 3, 4, 5, 6], [
    ⟨4, 1, 2, 4, 6, ⟨-4, -5, 0, 1, -4, 0⟩, ⟨-4, -4, -1, 1, -1, -3⟩, ⟨-4, -4, -4, 1, -4, -4⟩⟩,
    ⟨4, 1, 2, 5, 6, ⟨0, 0, 0, 0, 0, 0⟩, ⟨12, 0, -4, -3, -4, 3⟩, ⟨-1, 0, -1, 0, 1, 0⟩⟩,
    ⟨4, 1, 3, 5, 6, ⟨-3, 0, -3, 0, 3, 0⟩, ⟨-9, 0, -1, 4, 5, -4⟩, ⟨-4, 0, -4, 0, 4, 0⟩⟩,
    ⟨4, 2, 3, 4, 6, ⟨1, 1, 0, -1, 0, 0⟩, ⟨7, 4, 3, -4, -3, 0⟩, ⟨1, 0, 7, 3, -4, -3⟩⟩],
    [(true, true, false), (true, true, true)]⟩

/-- The triangle `P, Q, N`. -/
def cellPQN2 : Cell := ⟨false, 128, .P, .Q, .N, [1, 2, 4, 6], [
    ⟨4, 1, 2, 4, 6, ⟨0, 0, 0, 0, 0, 0⟩, ⟨-256, -262, -16, -10, -256, -16⟩, ⟨-256, -45, 11, -49, -105, 11⟩⟩],
    [(false, true, true)]⟩

/-- The triangle `W, K, U`. -/
def cellWKU : Cell := ⟨true, 128, .W, .K, .U, [0, 1, 2, 3, 4], [
    ⟨4, 0, 1, 2, 3, ⟨262144, -262144, 262144, 21516, 109204, -39063⟩, ⟨225037, -253605, -149991, -108894, 100293, -102857⟩, ⟨73136, 262144, 22195, 165291, -174373, -262144⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨-262144, 121805, -165301, 164544, -111169, 80390⟩, ⟨-262144, 201659, 173911, 113735, -51344, 134160⟩, ⟨262144, 235728, 262144, 262144, -105923, 79539⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨-262144, -262144, 262144, 262144, 209908, 262144⟩, ⟨53649, 69657, 177153, 262144, -136629, -3142⟩, ⟨-110066, 42600, 71584, 262144, 262144, -70653⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨-262144, -262144, -202895, 262144, 63665, -16230⟩, ⟨262144, -219499, -179197, 33805, 262144, 88363⟩, ⟨-23699, -201170, 261132, 150094, -252653, 101099⟩⟩],
    [(true, false, false), (false, true, false), (true, true, false), (false, true, true), (true, true, true)]⟩

/-- The triangle `Z, W, U`. -/
def cellZWU : Cell := ⟨true, 128, .Z, .W, .U, [0, 1, 2, 3, 4], [
    ⟨4, 0, 1, 2, 3, ⟨-110398, -115036, -119095, -125554, -131072, -121305⟩, ⟨10454, -74348, -91282, -16417, 131072, -66272⟩, ⟨-42269, 131072, -8281, 75843, -56235, -131072⟩⟩,
    ⟨4, 0, 1, 2, 4, ⟨126366, 132061, 130063, 124528, 124792, 117179⟩, ⟨-118265, 56886, 131072, 91289, -115220, 87835⟩, ⟨127894, 95184, 131072, -11378, -131072, -34685⟩⟩,
    ⟨4, 0, 2, 3, 4, ⟨-9883, 14882, -2489, -184, 13719, -14882⟩, ⟨-131072, -131072, 131072, 131072, 82605, 131072⟩, ⟨-10440, 131072, -30566, -17497, 94347, -96751⟩⟩,
    ⟨4, 1, 2, 3, 4, ⟨23587, -5247, 17972, -1918, -23587, 7533⟩, ⟨-71482, -131072, -111247, 77881, -8255, -65752⟩, ⟨-81280, -50745, 131072, 107433, -8533, 17335⟩⟩],
    [(true, true, false), (false, true, true), (true, true, true)]⟩
/-! ### The parameters -/

theorem InT0.good {x z g : ℝ} (h : InT0 x z g) : simplex0.Good x z g := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, hx, hz, hg⟩ := h
  refine ⟨⟨a, b, c, d, ?_, ha, hb, hc, hd, hs, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [simplex0]) <;> (try push_cast) <;> linarith

/-! ### The corners -/

local macro "corner" : tactic => `(tactic| (ext i; fin_cases i <;> simp [corF, envP, Env.cor, V3.fn] <;> ring))

/-! ### The calculations -/

theorem okABC : cellABC.ok simplex0 = true := by decide +kernel
theorem okACZ : cellACZ.ok simplex0 = true := by decide +kernel
theorem okAHZ : cellAHZ.ok simplex0 = true := by decide +kernel
theorem okAPB : cellAPB.ok simplex0 = true := by decide +kernel
theorem okBNC : cellBNC.ok simplex0 = true := by decide +kernel
theorem okHZU : cellHZU.ok simplex0 = true := by decide +kernel
theorem okMKZ : cellMKZ.ok simplex0 = true := by decide +kernel
theorem okMZC : cellMZC.ok simplex0 = true := by decide +kernel
theorem okC : cellC.ok simplex0 = true := by decide +kernel
theorem okNMC : cellNMC.ok simplex0 = true := by decide +kernel
theorem okNRM : cellNRM.ok simplex0 = true := by decide +kernel
theorem okOHU : cellOHU.ok simplex0 = true := by decide +kernel
theorem okPNB : cellPNB.ok simplex0 = true := by decide +kernel
theorem okQ : cellQ.ok simplex0 = true := by decide +kernel
theorem okPQN : cellPQN.ok simplex0 = true := by decide +kernel
theorem okPQN2 : cellPQN2.ok simplex0 = true := by decide +kernel
theorem okWKU : cellWKU.ok simplex0 = true := by decide +kernel
theorem okZWU : cellZWU.ok simplex0 = true := by decide +kernel

theorem atO (x z : ℝ) : ![1, 1, 1] = corF x z .O := by corner
theorem atA (x z : ℝ) : ![1, 0, 0] = corF x z .A := by corner
theorem atK (x z : ℝ) : ![1, 1, 0] = corF x z .K := by corner
theorem atN (x z : ℝ) : ![1, 0, -1] = corF x z .N := by corner
theorem atQ (x z : ℝ) : ![2, -1, -1] = corF x z .Q := by corner
theorem atR (x z : ℝ) : ![1, 1, -2] = corF x z .R := by corner
theorem atW (x z : ℝ) : ![14, 9, 0] = corF x z .W := by corner
theorem atZ (x z : ℝ) : ![2 * x - 1, z, 0] = corF x z .Z := by corner
theorem atH (x z : ℝ) : ![2 * x - 1 - z, z, z] = corF x z .H := by corner
theorem atU (x z : ℝ) : ![2 * x - 1, 2 * x - 1, 2 * z] = corF x z .U := by corner
theorem atC (x z : ℝ) : ![x, z, x - 1] = corF x z .C := by corner
theorem atB (x z : ℝ) : ![x + z, 0, x - 1] = corF x z .B := by corner
theorem atM (x z : ℝ) : ![x + z, x + z, 2 * (x - 1)] = corF x z .M := by corner
theorem atP (x z : ℝ) : ![1 + z, x - 1, x - 1] = corF x z .P := by corner

/-- **Forces at all views.** For all parameters in the interior of the tetrahedron there are forces in balance at each view of the 55 cones. -/
theorem systems {x z g : ℝ} (h : InT0 x z g) : SystemsAt (Loaded x z g) x z := by
  rw [SystemsAt, atO x z, atA x z, atK x z, atN x z, atQ x z, atR x z, atW x z, atZ x z, atH x z, atU x z, atC x z, atB x z, atM x z, atP x z]
  replace h := h.good
  exact {
    ABC := ⟨(on02 (C := cellABC) okABC (by decide) h :), (on12 (C := cellABC) okABC (by decide) h :), (on3 (C := cellABC) okABC (by decide) h :)⟩
    ACZ := ⟨(on12 (C := cellACZ) okACZ (by decide) h :), (on3 (C := cellACZ) okACZ (by decide) h :)⟩
    AHZ := ⟨(on1c (C := cellAHZ) okAHZ (by decide) h :), (on2c (C := cellAHZ) okAHZ (by decide) h :), (on01 (C := cellAHZ) okAHZ (by decide) h :), (on02 (C := cellAHZ) okAHZ (by decide) h :), (on12 (C := cellAHZ) okAHZ (by decide) h :), (on3 (C := cellAHZ) okAHZ (by decide) h :)⟩
    APB := ⟨(on1c (C := cellAPB) okAPB (by decide) h :), (on2c (C := cellAPB) okAPB (by decide) h :), (on01 (C := cellAPB) okAPB (by decide) h :), (on02 (C := cellAPB) okAPB (by decide) h :), (on12 (C := cellAPB) okAPB (by decide) h :), (on3 (C := cellAPB) okAPB (by decide) h :)⟩
    BNC := (on3 (C := cellBNC) okBNC (by decide) h :)
    HZU := ⟨(on2c (C := cellHZU) okHZU (by decide) h :), (on02 (C := cellHZU) okHZU (by decide) h :), (on12 (C := cellHZU) okHZU (by decide) h :), (on3 (C := cellHZU) okHZU (by decide) h :)⟩
    MKZ := ⟨(on01 (C := cellMKZ) okMKZ (by decide) h :), (on02 (C := cellMKZ) okMKZ (by decide) h :), (on3 (C := cellMKZ) okMKZ (by decide) h :)⟩
    MZC := (on3 (C := cellMZC) okMZC (by decide) h :)
    NMC := ⟨(on1c (C := cellNMC) okNMC (by decide) h :), (on0c (C := cellC) okC (by decide) h :), (on01 (C := cellNMC) okNMC (by decide) h :), (on02 (C := cellNMC) okNMC (by decide) h :), (on12 (C := cellNMC) okNMC (by decide) h :), (on3 (C := cellNMC) okNMC (by decide) h :)⟩
    NRM := ⟨(on1c (C := cellNRM) okNRM (by decide) h :), (on01 (C := cellNRM) okNRM (by decide) h :), (on12 (C := cellNRM) okNRM (by decide) h :), (on3 (C := cellNRM) okNRM (by decide) h :)⟩
    OHU := ⟨(on0c (C := cellOHU) okOHU (by decide) h :), (on01 (C := cellOHU) okOHU (by decide) h :), (on02 (C := cellOHU) okOHU (by decide) h :), (on3 (C := cellOHU) okOHU (by decide) h :)⟩
    PNB := ⟨(on01 (C := cellPNB) okPNB (by decide) h :), (on12 (C := cellPNB) okPNB (by decide) h :), (on3 (C := cellPNB) okPNB (by decide) h :)⟩
    PQN := ⟨(on0c (C := cellQ) okQ (by decide) h :), (on01 (C := cellPQN) okPQN (by decide) h :), (on3 (C := cellPQN) okPQN (by decide) h :)⟩
    QN := (on12 (C := cellPQN2) okPQN2 (by decide) h :)
    WKU := ⟨(on0c (C := cellWKU) okWKU (by decide) h :), (on1c (C := cellWKU) okWKU (by decide) h :), (on01 (C := cellWKU) okWKU (by decide) h :), (on12 (C := cellWKU) okWKU (by decide) h :), (on3 (C := cellWKU) okWKU (by decide) h :)⟩
    ZWU := ⟨(on01 (C := cellZWU) okZWU (by decide) h :), (on12 (C := cellZWU) okZWU (by decide) h :), (on3 (C := cellZWU) okZWU (by decide) h :)⟩ }

end ThreefoldRigid
