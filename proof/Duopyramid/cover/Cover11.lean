module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover11
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (37944295488, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (47608070208, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (37944332352, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944365120, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608074304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35796824128, ⟨(.branch .ac 1 1 (.witness 0x8080818088889b) .order), .order, (.branch .ac 1 1 (.witness 0x8080818088889b) .order), .order, .order, .order⟩),
  (37944307776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944340544, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47607984192, ⟨(.branch .ac 1 1 (.witness 0x8080818088889b) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x8080818088889b) .order) .order), (.branch .bd 1 1 .order (.witness 0x8080818088889b)), .order, .order⟩),
  (47608082496, ⟨(.witness 0x8080818088889b), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), .order, .order⟩),
  (37944300096, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944332864, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944365632, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608074816, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944304192, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944336960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (47608078912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35796824640, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36870566464, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944341056, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944373824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47607984704, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608017472, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608050240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (47608083008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35796825664, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37944309312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944342080, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47607985728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608084032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944313408, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37944346176, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (46534248000, ⟨(.branch .ac 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), .order, .order⟩),
  (46534280768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608088128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35794812992, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)))))⟩),
  (37942198336, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.witness 0x8080818088889b) (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.witness 0x8080818088889b) (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.witness 0x80808180818182)))⟩),
  (37942296640, ⟨.order, (.branch .ac 1 1 (.witness 0x8080818088889b) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x8080818088889b))⟩),
  (37942235200, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37942267968, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (37942300736, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (46532268096, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (47605985344, ⟨(.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))⟩),
  (35794813504, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36868555328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942231616, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942264384, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532264512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (37942235712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942268480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942301248, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532268608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942272576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942305344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532272704, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47605985856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (37942199872, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942298176, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942203968, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942236736, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942269504, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942302272, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532269632, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39015974464, ⟨(.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (39016040000, ⟨(.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x8080818088889b)⟩),
  (47605876288, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)))⟩),
  (47605909056, ⟨(.witness 0x80808180818182), (.branch .ab 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)))⟩),
  (47605974592, ⟨(.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.witness 0x8080818088889b)) .order), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)))⟩),
  (47606007360, ⟨(.branch .ac 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))) (.branch .ab 1 1 (.branch .bd 2 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))⟩),
  (39016044096, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47605913152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47605945920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47605978688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606011456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47605986880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606019648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27188135488, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (35792629824, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) .order))⟩),
  (35792662592, ⟨(.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (35792695360, ⟨(.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (35792728128, ⟨(.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (44382695488, ⟨(.witness 0x8080818088889b), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .ad 1 1 (.witness 0x8080818088889b) (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b))), (.witness 0x8080818088889b)⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def codes : List ℕ := ((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ ((b48.map Prod.fst) ++ (b56.map Prod.fst))) ++ ((b64.map Prod.fst) ++ ((b72.map Prod.fst) ++ (b80.map Prod.fst)))))
theorem checked : Proved codes := (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (merge (batch_sound ok48) (batch_sound ok56))) (merge (batch_sound ok64) (merge (batch_sound ok72) (batch_sound ok80)))))
theorem complete : (Enum.suffixes 1 4166 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4166) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover11
