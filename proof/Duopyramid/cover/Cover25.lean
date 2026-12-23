module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover25
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (19019596056, ⟨(.witness 0x8080818088889b), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), .order, .order⟩),
  (27609530648, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28683305240, ⟨(.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), .order, (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x8080818088889b), .order, .order⟩),
  (36199465240, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (38346981656, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (19019600152, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, .order⟩),
  (27609534744, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28683276568, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (28683309336, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199469336, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37273243928, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346952984, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (38347018520, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609542936, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (28683317528, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (36199481624, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (37273256216, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789416216, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863190808, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19019600664, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609535256, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683277080, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683309848, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199469848, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (37273211672, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273244440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346953496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346986264, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38347019032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (19019604760, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609539352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683313944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (37273248536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346990360, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609543448, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683285272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683318040, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273219864, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273252632, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346961688, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (38346994456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38347027224, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199482136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273256728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346965784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346998552, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38347031320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44789416728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (45863191320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936900376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936933144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936965912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609544472, ⟨.order, .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (28683319064, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36199479064, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346995480, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (37273257752, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346999576, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45863192344, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936934168, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199483672, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37273258264, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38347000088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789418264, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (45863192856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936934680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19017498904, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b)))⟩),
  (19017531672, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (27607433496, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))⟩),
  (27607466264, ⟨(.witness 0x8080818088889b), (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))⟩),
  (36197368088, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))⟩),
  (36197400856, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x7e82877f8990a6), (.witness 0x7e82877f898fa7)⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (36197433624, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), .order⟩),
  (36197466392, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))⟩),
  (28681212184, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (37271114008, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) .order)), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), .order⟩),
  (37271146776, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37271212312, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))⟩),
  (29754949912, ⟨(.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ad 1 1 .order (.witness 0x8080818088889b))⟩),
  (29754986776, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (39418626328, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (48008560920, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, .order⟩),
  (39418663192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008597784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (19017499416, ⟨(.witness 0x8080818088889b), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))⟩),
  (19017532184, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27607434008, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (27607466776, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (36197368600, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (36197401368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197434136, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197466904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (20091274008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681175832, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))⟩),
  (28681208600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681241368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (37271143192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271208728, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681179928, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681212696, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681245464, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271147288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271180056, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271212824, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (29754950424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754983192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344852248, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (38344885016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344917784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344950552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754987288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344856344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (38344889112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344921880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344954648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344925976, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344958744, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418626840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418692376, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008561432, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (48008626968, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418663704, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418696472, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008598296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008631064, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418700568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008635160, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754951448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (29754988312, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344857368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344890136, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344922904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344955672, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418664728, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418697496, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008599320, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (48008632088, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418628376, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48008562968, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39418665240, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418698008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008534296, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), .order⟩),
  (48008599832, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008632600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (48008575256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082304792, ⟨.order, .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (49082341656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082374424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (19000819992, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), .order, .order⟩),
  (19000852760, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19000820504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (19000853272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (28664529688, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28664533784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28664534808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36180756760, ⟨.order, .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37254502680, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (38328244504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27605348632, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ad 1 1 (.witness 0x80808180818182) .order)⟩),
  (27605381400, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (27605414168, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (36195287320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36195320088, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36195352856, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44785221912, ⟨.order, .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order)⟩),
  (44785254680, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44785287448, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (28679123736, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (37269025560, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37269058328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37269123864, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37269029656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37269062424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37269127960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45858964248, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45858997016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (45859062552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38342803736, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46932738328, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (38342804248, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38342869784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46932738840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46932804376, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18998722840, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order))⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (18998755608, ⟨.order, .order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order))⟩),
  (18998726936, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (18998759704, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (28662432536, ⟨.order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28662436632, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29736182552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18981957912, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18981994776, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (18982027544, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27571929368, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27571962136, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28645671704, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28645704472, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def codes : List ℕ := (((((b0.map Prod.fst) ++ ((b8.map Prod.fst) ++ (b16.map Prod.fst))) ++ ((b24.map Prod.fst) ++ ((b32.map Prod.fst) ++ (b40.map Prod.fst)))) ++ (((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))) ++ ((b72.map Prod.fst) ++ ((b80.map Prod.fst) ++ (b88.map Prod.fst))))) ++ ((((b96.map Prod.fst) ++ ((b104.map Prod.fst) ++ (b112.map Prod.fst))) ++ ((b120.map Prod.fst) ++ ((b128.map Prod.fst) ++ (b136.map Prod.fst)))) ++ (((b144.map Prod.fst) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst))) ++ (((b168.map Prod.fst) ++ (b176.map Prod.fst)) ++ ((b184.map Prod.fst) ++ (b192.map Prod.fst))))))
theorem checked : Proved codes := (merge (merge (merge (merge (batch_sound ok0) (merge (batch_sound ok8) (batch_sound ok16))) (merge (batch_sound ok24) (merge (batch_sound ok32) (batch_sound ok40)))) (merge (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))) (merge (batch_sound ok72) (merge (batch_sound ok80) (batch_sound ok88))))) (merge (merge (merge (batch_sound ok96) (merge (batch_sound ok104) (batch_sound ok112))) (merge (batch_sound ok120) (merge (batch_sound ok128) (batch_sound ok136)))) (merge (merge (batch_sound ok144) (merge (batch_sound ok152) (batch_sound ok160))) (merge (merge (batch_sound ok168) (batch_sound ok176)) (merge (batch_sound ok184) (batch_sound ok192))))))
theorem complete : (Enum.suffixes 1 4656 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4656) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover25
