module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover09
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (37810864483, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945114979, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743009123, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37810868579, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742980451, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737134947, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37810876771, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47608803683, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47743021411, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737136483, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810878307, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474554723, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810882403, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810602339, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37810635107, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47474377059, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (37944824163, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (47608598883, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (35931554147, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005328739, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079070563, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742746979, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931558243, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38079041891, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (47742751075, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742816611, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803235171, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931555683, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (37005330275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38079072099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742748515, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (37139548003, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (38213289827, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734861667, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37808603491, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398570851, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46532792675, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order⟩),
  (37808506723, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (37808605027, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398572387, ⟨.order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (38882346851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128184163, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736610659, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (37810352483, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (37810418019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474094435, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (47474127203, ⟨(.witness 0x8080877e8c9081), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (36734599523, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (37808243043, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (37808275811, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37808341347, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (46398308707, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (37808316771, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37808349539, ⟨.order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47472030051, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (38076682595, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (38076780899, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666748259, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (39150522723, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36732416355, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩),
  (36732514659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322482019, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def codes : List ℕ := ((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ (b56.map Prod.fst))))
theorem checked : Proved codes := (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (batch_sound ok56))))
theorem complete : (Enum.suffixes 0 33824 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 0 33824) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover09
