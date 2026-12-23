module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover31
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (27609530403, ⟨(.witness 0x80808180818182), .order, (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))), (.witness 0x8080818088889b), .order, .order⟩),
  (28683304995, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))) (.branch .ac 1 1 (.branch .bd 2 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b))), (.witness 0x8080818088889b), .order, .order⟩),
  (38346981411, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (46936916003, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (27609534499, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), .order, .order⟩),
  (38346952739, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), .order, .order⟩),
  (46936920099, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010727459, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (27609542691, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45863186467, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936928291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936936483, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27609535011, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683276835, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683309603, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346953251, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (38346986019, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38347018787, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936920611, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936953379, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010727971, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683313699, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346990115, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609543203, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (28683317795, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273219619, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273252387, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346961443, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346994211, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38347026979, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45863186979, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936928803, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (48010703395, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010736163, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46936936995, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010744355, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609544227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28683318819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36199478819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37273253411, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (38346995235, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863188003, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936929827, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48010671651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38346999331, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45863196195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936938019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936939043, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (27607433251, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (27607466019, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))⟩),
  (36197466147, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (44787400739, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (28681179171, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) .order), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order⟩),
  (45861146659, ⟨(.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (29754949667, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x808081808888a0)), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (46934818851, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x817f818489909f))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x817f81858b90a2))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x817f81848b90a3) (.witness 0x8080818088889b))), .order, (.witness 0x817f81858b90a2), .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (46934822947, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46934888483, ⟨.order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (48008572963, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), .order⟩),
  (49082372131, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (27607433763, ⟨(.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.witness 0x8080818088889b), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.witness 0x8080818088889b)⟩),
  (27607466531, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197466659, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44787401251, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (28681208355, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271208483, ⟨(.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681212451, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681245219, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37271212579, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754950179, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344852003, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 (.witness 0x818080858990a5) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x818080858a90a2))))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 (.witness 0x818080858990a5) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x818080858a90a2))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.witness 0x827f80848a91a2), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.witness 0x827f80848a91a2)⟩),
  (38344884771, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (38344950307, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934819363, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934917667, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754987043, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344888867, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344954403, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934823459, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934856227, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (46934888995, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934921763, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344925731, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344958499, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008573475, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008606243, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008639011, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082372643, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (49082413603, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29754951203, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46934820387, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29754988067, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344857123, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344889891, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344955427, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934824483, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (46934857251, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934890019, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934922787, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418664483, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (39418697251, ⟨(.witness 0x7f837d83889285), (.witness 0x81837e848c9285), (.witness 0x80827d848c968a), (.witness 0x81837e848c978a), (.witness 0x838280848a9589), (.witness 0x82827f848c978c)⟩),
  (49082340899, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082373667, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (49082374691, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (19000819747, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (27590819875, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28664565795, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38328242211, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (19000820259, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27590820387, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38328238627, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27590821411, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (28664534563, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27605348387, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (27605381155, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27605413923, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (44785283107, ⟨.order, .order, (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), .order, .order⟩),
  (44785315875, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (44785324067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28679090723, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (28679123491, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37269025315, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37269058083, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37269123619, ⟨.order, (.witness 0x827e7c848c9084), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45858992675, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45859058211, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45859090979, ⟨(.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45859066403, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (46932742179, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46932742691, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46932808227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48006485539, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18998722595, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order)⟩),
  (18998726691, ⟨(.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (27588722723, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (27588726819, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (36178669603, ⟨(.branch .bd 1 1 (.witness 0x80808180818182) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28662465059, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29736210467, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18981957667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18982023203, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27571965987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28645708323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38309384739, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def codes : List ℕ := (((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))))) ++ ((((b72.map Prod.fst) ++ (b80.map Prod.fst)) ++ ((b88.map Prod.fst) ++ (b96.map Prod.fst))) ++ (((b104.map Prod.fst) ++ (b112.map Prod.fst)) ++ ((b120.map Prod.fst) ++ ((b128.map Prod.fst) ++ (b136.map Prod.fst))))))
theorem checked : Proved codes := (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))))) (merge (merge (merge (batch_sound ok72) (batch_sound ok80)) (merge (batch_sound ok88) (batch_sound ok96))) (merge (merge (batch_sound ok104) (batch_sound ok112)) (merge (batch_sound ok120) (merge (batch_sound ok128) (batch_sound ok136))))))
theorem complete : (Enum.suffixes 1 33825 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33825) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover31
