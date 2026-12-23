module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover05
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (36737122520, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945114840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474540760, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608791256, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743008984, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737126616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945086168, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474544856, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47608762584, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608795352, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742980312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743045848, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737134808, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474553048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608803544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737138904, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (45327073496, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400815320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535065816, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474557144, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608807640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737127128, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945086680, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945119448, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (47474545368, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608795864, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742980824, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743013592, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743046360, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737131224, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37810873048, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945123544, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (47474549464, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608799960, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743017688, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737135320, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945094872, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945127640, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47474553560, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608804056, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (47742989016, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743021784, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743054552, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737139416, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945098968, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945131736, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327074008, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400815832, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (46535033560, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474557656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608775384, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608808152, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742993112, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743025880, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743058648, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945128664, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (47608805080, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743022808, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737140440, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945132760, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327075032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400816856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474558680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608809176, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (47743026904, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737140952, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945133272, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327075544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400817368, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535067864, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474559192, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608809688, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47743027416, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474563288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608813784, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743031512, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736860376, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736893144, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810667736, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474278616, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (47474311384, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474344152, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474376920, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35797340376, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944824024, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608500440, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608533208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608598744, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (37005328600, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742746840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37005299928, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742718168, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742783704, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139546328, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655706328, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729480920, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (46803222744, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876964568, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139517656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655710424, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729452248, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729485016, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803194072, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803259608, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (47876935896, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877001432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736860888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36736893656, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37810668248, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47474279128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47474311896, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47474344664, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47474377432, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (35797336792, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36871111384, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37944820440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37944885976, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47608496856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608529624, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608562392, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (47608595160, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (35797340888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36871082712, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944824536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944857304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944890072, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608500952, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47608533720, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (47608566488, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608599256, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005296344, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37005329112, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (38079103704, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742714584, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742747352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742780120, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (47742812888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37005333208, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079107800, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742751448, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742816984, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931562712, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005304536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005337304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (38079046360, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079079128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742722776, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742755544, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742788312, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742821080, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37139546840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38213321432, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (44655706840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729448664, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803190488, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876965080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876997848, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877030616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139518168, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38213325528, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (44655710936, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729452760, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729485528, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803194584, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803227352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803260120, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876936408, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47877001944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (47877034712, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38213264088, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38213296856, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729456856, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729489624, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803198680, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803231448, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803264216, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (47876940504, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876973272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47877038808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803202776, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803235544, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803268312, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876944600, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47876977368, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (47877010136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005330136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742748376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37005334232, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079108824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742752472, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742818008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37139547864, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (44655707864, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876966104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139519192, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38213326552, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44655711960, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729453784, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729486552, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803195608, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (46803228376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803261144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876937432, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47877002968, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47877035736, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803236568, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876978392, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37139548376, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (44655708376, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729482968, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803224792, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876966616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139519704, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38213327064, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655712472, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729454296, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (45729487064, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803196120, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803228888, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803261656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876937944, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877003480, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877036248, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729495256, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (46803237080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876978904, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863700696, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937442520, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011184344, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863672024, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937413848, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011155672, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (48011221208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011253976, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011196632, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734763224, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734795992, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734861528, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45324828888, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37808570584, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (46398570712, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942726872, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46532792536, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472279768, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472312536, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606501592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606534360, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734763736, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (36734796504, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (36734829272, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (36734862040, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (45324829400, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37808571096, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46398571224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37942723288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942756056, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (37942788824, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37942821592, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46532788952, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37942760152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942792920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942825688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532793048, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (38882312920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (47472247512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472280280, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472313048, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (39016563416, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47606498008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47606530776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39016567512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606502104, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (47606534872, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740748504, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740752600, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740756696, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37808572120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46398572248, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37942761176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942826712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (46532794072, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47472314072, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (39016568536, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606503128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606535896, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740753624, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47472183512, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472216280, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (47472249048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472281816, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472314584, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39016569048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606438104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606503640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606536408, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740651736, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (47740655832, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740688600, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740721368, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740754136, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546023640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546056408, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48680278232, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814495960, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (28128182488, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128183000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128184024, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36718151896, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791893720, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736610520, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (36736643288, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47474028760, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def b312 : Batch := [
  (47474061528, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47474094296, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36736614616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736647384, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326549208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326581976, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400291032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400323800, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok312 : runBatch b312 = true := by decide +kernel
def b320 : Batch := [
  (46400356568, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474032856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474065624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474098392, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35797086936, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944570584, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944603352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608247000, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok320 : runBatch b320 = true := by decide +kernel
def b328 : Batch := [
  (47608279768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608345304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35797091032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944574680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944607448, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44387025624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46534509272, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608251096, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok328 : runBatch b328 = true := by decide +kernel
def b336 : Batch := [
  (47608283864, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608349400, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37005082840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521242840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45595017432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668759256, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742501080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37005050584, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok336 : runBatch b336 = true := by decide +kernel
def b344 : Batch := [
  (37005083352, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38078857944, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521243352, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594985176, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668727000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742468824, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742501592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742534360, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok344 : runBatch b344 = true := by decide +kernel
def b352 : Batch := [
  (47742567128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734501080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734533848, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36734599384, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, .order, .order⟩),
  (45324566744, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734505176, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734537944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (36734570712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok352 : runBatch b352 = true := by decide +kernel
def b360 : Batch := [
  (36734603480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (45324570840, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37808308440, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46398308568, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (37808312536, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (46398312664, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (37808251096, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37808283864, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok360 : runBatch b360 = true := by decide +kernel
def b368 : Batch := [
  (46398316760, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (38882050264, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471919320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471952088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471984856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472017624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472050392, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38882054360, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok368 : runBatch b368 = true := by decide +kernel
def b376 : Batch := [
  (47471956184, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47471988952, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472021720, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472054488, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47471993048, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472025816, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472058584, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942461144, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok376 : runBatch b376 = true := by decide +kernel
def b384 : Batch := [
  (37942493912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37942559448, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46532526808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37942498008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942530776, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942563544, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532530904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39016235736, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok384 : runBatch b384 = true := by decide +kernel
def b392 : Batch := [
  (39016301272, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606137560, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606268632, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39016305368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606174424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606207192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606239960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606272728, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok392 : runBatch b392 = true := by decide +kernel
def b400 : Batch := [
  (47606248152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606280920, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076747992, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (46666748120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (47740387544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150489816, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740391640, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740457176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok400 : runBatch b400 = true := by decide +kernel
def b408 : Batch := [
  (47740489944, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (38076719832, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076785368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666752728, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150486232, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740355288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740486360, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150490328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok408 : runBatch b408 = true := by decide +kernel
def b416 : Batch := [
  (47740392152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740424920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740457688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740490456, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150527192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740429016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740461784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740494552, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok416 : runBatch b416 = true := by decide +kernel
def b424 : Batch := [
  (47740465880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740498648, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39284707544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874576600, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874609368, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874642136, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874674904, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874707672, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok424 : runBatch b424 = true := by decide +kernel
def b432 : Batch := [
  (47874617560, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948449496, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39284744920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47874613976, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47874679512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47874712280, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874618072, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47874650840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok432 : runBatch b432 = true := by decide +kernel
def b440 : Batch := [
  (47874683608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47874716376, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48948454104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948458200, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28127920344, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127924440, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27188396760, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28396359896, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok440 : runBatch b440 = true := by decide +kernel
def b448 : Batch := [
  (28396356312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36732416216, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36732448984, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (45322481880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (36732420312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36732453080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322354904, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322387672, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok448 : runBatch b448 = true := by decide +kernel
def b456 : Batch := [
  (45322453208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322485976, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37806227672, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396096728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396129496, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396162264, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396195032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396227800, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok456 : runBatch b456 = true := by decide +kernel
def b464 : Batch := [
  (37940380376, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37940413144, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37940478680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125823192, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125827288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28109062360, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok464 : runBatch b464 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ ((b8.map Prod.fst) ++ (b16.map Prod.fst))) ++ (((b24.map Prod.fst) ++ (b32.map Prod.fst)) ++ ((b40.map Prod.fst) ++ (b48.map Prod.fst)))) ++ (((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))) ++ (((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst))))) ++ ((((b112.map Prod.fst) ++ ((b120.map Prod.fst) ++ (b128.map Prod.fst))) ++ (((b136.map Prod.fst) ++ (b144.map Prod.fst)) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst)))) ++ ((((b168.map Prod.fst) ++ (b176.map Prod.fst)) ++ ((b184.map Prod.fst) ++ (b192.map Prod.fst))) ++ (((b200.map Prod.fst) ++ (b208.map Prod.fst)) ++ ((b216.map Prod.fst) ++ (b224.map Prod.fst)))))) ++ (((((b232.map Prod.fst) ++ ((b240.map Prod.fst) ++ (b248.map Prod.fst))) ++ (((b256.map Prod.fst) ++ (b264.map Prod.fst)) ++ ((b272.map Prod.fst) ++ (b280.map Prod.fst)))) ++ ((((b288.map Prod.fst) ++ (b296.map Prod.fst)) ++ ((b304.map Prod.fst) ++ (b312.map Prod.fst))) ++ (((b320.map Prod.fst) ++ (b328.map Prod.fst)) ++ ((b336.map Prod.fst) ++ (b344.map Prod.fst))))) ++ ((((b352.map Prod.fst) ++ ((b360.map Prod.fst) ++ (b368.map Prod.fst))) ++ (((b376.map Prod.fst) ++ (b384.map Prod.fst)) ++ ((b392.map Prod.fst) ++ (b400.map Prod.fst)))) ++ ((((b408.map Prod.fst) ++ (b416.map Prod.fst)) ++ ((b424.map Prod.fst) ++ (b432.map Prod.fst))) ++ (((b440.map Prod.fst) ++ (b448.map Prod.fst)) ++ ((b456.map Prod.fst) ++ (b464.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (merge (batch_sound ok8) (batch_sound ok16))) (merge (merge (batch_sound ok24) (batch_sound ok32)) (merge (batch_sound ok40) (batch_sound ok48)))) (merge (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))) (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (batch_sound ok104))))) (merge (merge (merge (batch_sound ok112) (merge (batch_sound ok120) (batch_sound ok128))) (merge (merge (batch_sound ok136) (batch_sound ok144)) (merge (batch_sound ok152) (batch_sound ok160)))) (merge (merge (merge (batch_sound ok168) (batch_sound ok176)) (merge (batch_sound ok184) (batch_sound ok192))) (merge (merge (batch_sound ok200) (batch_sound ok208)) (merge (batch_sound ok216) (batch_sound ok224)))))) (merge (merge (merge (merge (batch_sound ok232) (merge (batch_sound ok240) (batch_sound ok248))) (merge (merge (batch_sound ok256) (batch_sound ok264)) (merge (batch_sound ok272) (batch_sound ok280)))) (merge (merge (merge (batch_sound ok288) (batch_sound ok296)) (merge (batch_sound ok304) (batch_sound ok312))) (merge (merge (batch_sound ok320) (batch_sound ok328)) (merge (batch_sound ok336) (batch_sound ok344))))) (merge (merge (merge (batch_sound ok352) (merge (batch_sound ok360) (batch_sound ok368))) (merge (merge (batch_sound ok376) (batch_sound ok384)) (merge (batch_sound ok392) (batch_sound ok400)))) (merge (merge (merge (batch_sound ok408) (batch_sound ok416)) (merge (batch_sound ok424) (batch_sound ok432))) (merge (merge (batch_sound ok440) (batch_sound ok448)) (merge (batch_sound ok456) (batch_sound ok464)))))))
theorem complete : (Enum.suffixes 0 4616 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 0 4616) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover05
