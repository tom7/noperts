module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover06
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (28147187992, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (37945114904, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (46400799000, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (47743009048, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (28147192088, ⟨(.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order, .order, .order, .order⟩),
  (37945086232, ⟨(.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), .order, .order, .order, .order, .order⟩),
  (46400803096, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (46535053592, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47742980376, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (47743045912, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28147200280, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327069464, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400811288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535061784, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400819480, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535069976, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (28147192600, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945086744, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945119512, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400803608, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535021336, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535054104, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742980888, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743013656, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (47743046424, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28147196696, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37810873112, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945123608, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535058200, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743017752, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28147200792, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945094936, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (37945127704, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45327069976, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400811800, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535062296, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608771352, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608804120, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742989080, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743021848, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (47743054616, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400819992, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535070488, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742997272, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743030040, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743062808, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28147201816, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737136408, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (37945128728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327071000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400812824, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535063320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474554648, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743022872, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945132824, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535067416, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (47743026968, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45327079192, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400821016, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535071512, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608813336, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743031064, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400822040, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535072536, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (47743032088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28146925848, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), .order, .order⟩),
  (28146958616, ⟨(.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order, .order, .order, .order⟩),
  (37810667800, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x8080818088889b)), .order, .order⟩),
  (46400536856, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (46400569624, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (46400602392, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474376984, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (27207405848, ⟨.order, .order, (.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .bd 1 1 .order (.witness 0x8080818088889b)), .order, .order⟩),
  (37944824088, ⟨(.branch .ac 1 1 (.witness 0x8080818088889b) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x8080877e8b90a3)), .order, .order⟩),
  (46534758680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46534791448, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608598808, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (28415394072, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521488664, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 .order (.witness 0x8080818088889b)), (.witness 0x8080818088889b), .order, .order⟩),
  (46669005080, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (28415365400, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521492760, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (45595267352, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (46668976408, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46669041944, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655718680, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (45729493272, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46937440536, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (46937411864, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937477400, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28146926360, ⟨(.witness 0x8080818088889b), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order⟩),
  (28146959128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37810668312, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46400537368, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (46400570136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46400602904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (47474377496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27207402264, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28281176856, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944820504, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37944886040, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534787864, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608595224, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27207406360, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (28281148184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944824600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944857368, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944890136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534791960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534824728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608599320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28415394584, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (37005296408, ⟨(.witness 0x8080818088889b), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order⟩),
  (37005329176, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079103768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44521489176, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (45595263768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46669005592, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742714648, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (47742747416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (47742780184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742812952, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28415365912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005300504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005333272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079107864, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44521493272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45595235096, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (45595267864, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668976920, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46669042456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742718744, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742751512, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742784280, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742817048, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005304600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (37005337368, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079046424, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079079192, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45595271960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46669013784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742788376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742821144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44655719192, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (45729461016, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729493784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803202840, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803235608, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803268376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46937441048, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011248408, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46937412376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (46937477912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011252504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46937449240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011256600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011162392, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011195160, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011227928, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28415395608, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (44521490200, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46669006616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28415366936, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005301528, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005334296, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079108888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44521494296, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45595236120, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (45595268888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668977944, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (46669043480, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742719768, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742752536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742785304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742818072, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729482520, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (46803224344, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (38213326616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729486616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803228440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47877003032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47877035800, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729494808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803236632, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (47876978456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45863700248, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937442072, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863671576, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46937413400, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (46937478936, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011220760, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011253528, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (48011196184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46937443096, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937414424, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937479960, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011254552, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011197208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28144828696, ⟨(.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩),
  (28144861464, ⟨(.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .bd 1 1 .order (.witness 0x8080818088889b)), .order, .order, .order, .order⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (36734861592, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩),
  (45324796184, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398439704, ⟨(.witness 0x8080818088889b), (.branch .ac 1 1 .order (.witness 0x8080818088889b)), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (46398472472, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, .order, .order⟩),
  (46398505240, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398538008, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46532661528, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46532694296, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (46532759832, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740649752, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (47740621080, ⟨(.witness 0x8080818088889b), .order, .order, .order, .order, .order⟩),
  (47740686616, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (48546021656, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48680243480, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28144829208, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), .order⟩),
  (28144861976, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (28144894744, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (36734862104, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (45324796696, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (29218636568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398440216, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), .order⟩),
  (46398472984, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398505752, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398538520, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (37942821656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532690712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532789016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942825752, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532694808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532727576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532760344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532793112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (47740617496, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), .order⟩),
  (47740650264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740683032, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740715800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740654360, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740687128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740719896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740658456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (47740691224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740723992, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48546022168, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48680243992, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398441240, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398474008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46398506776, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46398539544, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (37942728472, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942761240, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942826776, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532695832, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532761368, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532794136, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47472248600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47472281368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (39016568600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606437656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606503192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47606535960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740651288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740655384, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740688152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47740720920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (47740753688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48546023192, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48680245016, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48680277784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48814495512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48546024216, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48680246040, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128215320, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (37791891736, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37926113560, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128215832, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37791892248, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37926109976, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28128216856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36718151448, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791893272, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (28146675992, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (28146708760, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (45326545176, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (45326577944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46400287000, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46400319768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46400352536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46400295192, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (46400327960, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400360728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27207152408, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944570648, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37944603416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44387021592, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534505240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534538008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (47608247064, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608279832, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608345368, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46534513432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46534546200, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47608353560, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44521247000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45595021592, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (46668763416, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742505240, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521247512, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45595022104, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668731160, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668796696, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742505752, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742571288, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def b312 : Batch := [
  (44655466264, ⟨.order, .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (45729240856, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46802982680, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28144566552, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (28144599320, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (36734599448, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.branch .ad 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.branch .ad 2 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)))))⟩),
  (45324534040, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, .order, .order⟩),
  (28144570648, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) .order)⟩)]
theorem ok312 : runBatch b312 = true := by decide +kernel
def b320 : Batch := [
  (28144603416, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28144636184, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36734603544, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (45324538136, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (29218373912, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, .order, .order⟩),
  (46398177560, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46398210328, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, .order⟩),
  (46398243096, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩)]
theorem ok320 : runBatch b320 = true := by decide +kernel
def b328 : Batch := [
  (46398275864, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (29218378008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46398181656, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order, (.witness 0x8080818088889b), .order⟩),
  (46398214424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46398247192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (46398279960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (46398251288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46398284056, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok328 : runBatch b328 = true := by decide +kernel
def b336 : Batch := [
  (47471931672, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order⟩),
  (47471964440, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471997208, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order⟩),
  (48545759512, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545763608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48545767704, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (29352559384, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942461208, ⟨(.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.witness 0x8080818088889b) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))⟩)]
theorem ok336 : runBatch b336 = true := by decide +kernel
def b344 : Batch := [
  (37942493976, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942559512, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (46532395800, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46532428568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532494104, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46532526872, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37942498072, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37942530840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok344 : runBatch b344 = true := by decide +kernel
def b352 : Batch := [
  (37942563608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532432664, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532465432, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532498200, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46532530968, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606182680, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47606248216, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48679977752, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok352 : runBatch b352 = true := by decide +kernel
def b360 : Batch := [
  (48679981848, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48680022808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29486813464, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666617112, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46666649880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666682648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (46666715416, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740387608, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, .order, .order⟩)]
theorem ok360 : runBatch b360 = true := by decide +kernel
def b368 : Batch := [
  (39150489880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740391704, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740490008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (47740399896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48814129432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814166296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48814199064, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48814231832, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩)]
theorem ok368 : runBatch b368 = true := by decide +kernel
def b376 : Batch := [
  (38076719896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076785432, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666654488, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666720024, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666752792, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740392216, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740424984, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740457752, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok376 : runBatch b376 = true := by decide +kernel
def b384 : Batch := [
  (39150527256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740400408, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740433176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740465944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740498712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48814129944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48814195480, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814166808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok384 : runBatch b384 = true := by decide +kernel
def b392 : Batch := [
  (48814232344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48814203672, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48814240536, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48948348696, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (48948385560, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48948418328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082634520, ⟨.order, .order, .order, .order, .order, .order⟩),
  (49082639128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok392 : runBatch b392 = true := by decide +kernel
def b400 : Batch := [
  (49082675992, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28127953176, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127957272, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37791629592, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (37791633688, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37791637784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (27188429592, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37925847832, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok400 : runBatch b400 = true := by decide +kernel
def b408 : Batch := [
  (28396392728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35912581400, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36986327320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38060069144, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28396389144, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35912581912, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38060065560, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (28142481688, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok408 : runBatch b408 = true := by decide +kernel
def b416 : Batch := [
  (28142514456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (45322350872, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322383640, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (45322449176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (45322457368, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396100888, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396133656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (46396166424, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok416 : runBatch b416 = true := by decide +kernel
def b424 : Batch := [
  (46396199192, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396231960, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46530319128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46530351896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46530417432, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46530450200, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47738310936, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47738278680, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok424 : runBatch b424 = true := by decide +kernel
def b432 : Batch := [
  (47738311448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47738344216, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47738376984, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125856024, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125860120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (36715802904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (37789544728, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (28109099288, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok432 : runBatch b432 = true := by decide +kernel
def b440 : Batch := [
  (37772775704, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37906993944, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok440 : runBatch b440 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ ((b8.map Prod.fst) ++ (b16.map Prod.fst))) ++ (((b24.map Prod.fst) ++ (b32.map Prod.fst)) ++ ((b40.map Prod.fst) ++ (b48.map Prod.fst)))) ++ (((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))) ++ (((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst))))) ++ ((((b112.map Prod.fst) ++ ((b120.map Prod.fst) ++ (b128.map Prod.fst))) ++ (((b136.map Prod.fst) ++ (b144.map Prod.fst)) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst)))) ++ (((b168.map Prod.fst) ++ ((b176.map Prod.fst) ++ (b184.map Prod.fst))) ++ (((b192.map Prod.fst) ++ (b200.map Prod.fst)) ++ ((b208.map Prod.fst) ++ (b216.map Prod.fst)))))) ++ (((((b224.map Prod.fst) ++ ((b232.map Prod.fst) ++ (b240.map Prod.fst))) ++ (((b248.map Prod.fst) ++ (b256.map Prod.fst)) ++ ((b264.map Prod.fst) ++ (b272.map Prod.fst)))) ++ (((b280.map Prod.fst) ++ ((b288.map Prod.fst) ++ (b296.map Prod.fst))) ++ (((b304.map Prod.fst) ++ (b312.map Prod.fst)) ++ ((b320.map Prod.fst) ++ (b328.map Prod.fst))))) ++ ((((b336.map Prod.fst) ++ ((b344.map Prod.fst) ++ (b352.map Prod.fst))) ++ (((b360.map Prod.fst) ++ (b368.map Prod.fst)) ++ ((b376.map Prod.fst) ++ (b384.map Prod.fst)))) ++ (((b392.map Prod.fst) ++ ((b400.map Prod.fst) ++ (b408.map Prod.fst))) ++ (((b416.map Prod.fst) ++ (b424.map Prod.fst)) ++ ((b432.map Prod.fst) ++ (b440.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (merge (batch_sound ok8) (batch_sound ok16))) (merge (merge (batch_sound ok24) (batch_sound ok32)) (merge (batch_sound ok40) (batch_sound ok48)))) (merge (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))) (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (batch_sound ok104))))) (merge (merge (merge (batch_sound ok112) (merge (batch_sound ok120) (batch_sound ok128))) (merge (merge (batch_sound ok136) (batch_sound ok144)) (merge (batch_sound ok152) (batch_sound ok160)))) (merge (merge (batch_sound ok168) (merge (batch_sound ok176) (batch_sound ok184))) (merge (merge (batch_sound ok192) (batch_sound ok200)) (merge (batch_sound ok208) (batch_sound ok216)))))) (merge (merge (merge (merge (batch_sound ok224) (merge (batch_sound ok232) (batch_sound ok240))) (merge (merge (batch_sound ok248) (batch_sound ok256)) (merge (batch_sound ok264) (batch_sound ok272)))) (merge (merge (batch_sound ok280) (merge (batch_sound ok288) (batch_sound ok296))) (merge (merge (batch_sound ok304) (batch_sound ok312)) (merge (batch_sound ok320) (batch_sound ok328))))) (merge (merge (merge (batch_sound ok336) (merge (batch_sound ok344) (batch_sound ok352))) (merge (merge (batch_sound ok360) (batch_sound ok368)) (merge (batch_sound ok376) (batch_sound ok384)))) (merge (merge (batch_sound ok392) (merge (batch_sound ok400) (batch_sound ok408))) (merge (merge (batch_sound ok416) (batch_sound ok424)) (merge (batch_sound ok432) (batch_sound ok440)))))))
theorem complete : (Enum.suffixes 0 4624 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 0 4624) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover06
