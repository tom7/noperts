module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover37
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (28145877272, ⟨(.witness 0x80808180818182), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28145910040, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37809619224, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (46399488280, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399521048, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (46399553816, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (47473328408, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28145881368, ⟨(.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (37809623320, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (46399492376, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (46399557912, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473332504, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (28145885464, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28145918232, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809561880, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37809594648, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (46399562008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473336600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28145889560, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (28145922328, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (45325758744, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (45325791512, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46399500568, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46399533336, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (46399566104, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46399508760, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46399541528, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399574296, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28145886488, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809562904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809628440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399497496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (46399563032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473337624, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28145890584, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809567000, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809632536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45325759768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399567128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473243416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (47473308952, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473341720, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399575320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473349912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28145891096, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36735825688, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37809633048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45325760280, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (46399502104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399567640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473243928, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473309464, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473342232, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37809637144, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (46399571736, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (47473346328, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (45325768472, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399510296, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399575832, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473317656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473350424, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399511320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399576856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473351448, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (28143780120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (28143812888, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) .order)⟩),
  (28143845656, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (36733813016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (45323747608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (28143784216, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ac 1 1 (.witness 0x8080818088889b) (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (28143816984, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (28143849752, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order)⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (36733817112, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)))))⟩),
  (45323751704, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, .order, .order⟩),
  (29217587480, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x808081808888a0), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (46397391128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397423896, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), .order⟩),
  (46397456664, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), .order⟩),
  (46397489432, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (29217591576, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (46397395224, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, .order⟩),
  (46397427992, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46397460760, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46397493528, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46397464856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46397497624, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (47471145240, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471178008, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (47471210776, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order⟩),
  (48544973080, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48544977176, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48544981272, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (28143781144, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (28143813912, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28143846680, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36733814040, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (45323748632, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29217588504, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807457560, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37807490328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807523096, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807555864, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397457688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397523224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (37807531288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807564056, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397400344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397465880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397498648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397531416, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471146264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471211800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47471244568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48544982296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545019160, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29217589016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46397392664, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46397425432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46397458200, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46397490968, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (37807466264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807531800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807564568, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397400856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46397466392, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397499160, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397531928, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471200024, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (47471232792, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.witness 0x80808180818182) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (38881306392, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (47471208216, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471273752, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471212312, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (47471245080, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471277848, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) .order)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (48544941848, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (48544974616, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48544982808, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545015576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545019672, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (48544975640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48544983832, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545020696, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127166744, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (28127170840, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37790843160, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37790847256, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (37790851352, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (28127167768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37790844184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37790852376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28127168280, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (36717102872, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37790844696, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37790852888, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28141695256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (28141728024, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (28141760792, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45321564440, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (45321597208, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (45321629976, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45321662744, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45321670936, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46395314456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46395347224, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46395379992, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46395412760, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46395445528, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (46395381016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395413784, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47469057816, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47469123352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47469156120, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125069592, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (28125073688, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125077784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (36715016472, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (29198819608, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37788746008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37788750104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37788758296, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37788755224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37788759320, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28108312856, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (37771989272, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37771990296, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def codes : List ℕ := (((((b0.map Prod.fst) ++ ((b8.map Prod.fst) ++ (b16.map Prod.fst))) ++ ((b24.map Prod.fst) ++ ((b32.map Prod.fst) ++ (b40.map Prod.fst)))) ++ (((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))) ++ ((b72.map Prod.fst) ++ ((b80.map Prod.fst) ++ (b88.map Prod.fst))))) ++ ((((b96.map Prod.fst) ++ ((b104.map Prod.fst) ++ (b112.map Prod.fst))) ++ ((b120.map Prod.fst) ++ ((b128.map Prod.fst) ++ (b136.map Prod.fst)))) ++ (((b144.map Prod.fst) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst))) ++ ((b168.map Prod.fst) ++ ((b176.map Prod.fst) ++ (b184.map Prod.fst))))))
theorem checked : Proved codes := (merge (merge (merge (merge (batch_sound ok0) (merge (batch_sound ok8) (batch_sound ok16))) (merge (batch_sound ok24) (merge (batch_sound ok32) (batch_sound ok40)))) (merge (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))) (merge (batch_sound ok72) (merge (batch_sound ok80) (batch_sound ok88))))) (merge (merge (merge (batch_sound ok96) (merge (batch_sound ok104) (batch_sound ok112))) (merge (batch_sound ok120) (merge (batch_sound ok128) (batch_sound ok136)))) (merge (merge (batch_sound ok144) (merge (batch_sound ok152) (batch_sound ok160))) (merge (batch_sound ok168) (merge (batch_sound ok176) (batch_sound ok184))))))
theorem complete : (Enum.suffixes 1 12816 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 12816) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover37
