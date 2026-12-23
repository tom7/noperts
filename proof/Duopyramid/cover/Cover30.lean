module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover30
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (18885378275, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28549087459, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44655182051, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45728956643, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46802698467, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18885382371, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (28549058787, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44655186147, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (45728927971, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46802669795, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (28549099747, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139034339, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (44655194339, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46802710755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876452579, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44655202531, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (45728977123, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46802718947, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655195875, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655199971, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44655204067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655205091, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18883281123, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18883313891, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (27473281251, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44653084899, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44653117667, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (44653150435, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (44653183203, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28546961635, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order⟩),
  (28546994403, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (45726830819, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (45726863587, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (45726929123, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800601315, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (29620768995, ⟨(.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order)⟩),
  (38210703587, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46800572643, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46800605411, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (46800638179, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (46800670947, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800703715, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48948084963, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48948121827, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948154595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800602851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874344675, ⟨.order, .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (48948086499, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (48948087523, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18866602211, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18866667747, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27456602339, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28530348259, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27456603875, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36046538467, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27471196387, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (36061130979, ⟨.order, .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (44651000035, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (44651065571, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651098339, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651131107, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (44651008227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651073763, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651106531, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (46798524643, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18864505059, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (18864570595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27454505187, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27454513379, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29601992931, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38191927523, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847740131, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (18847772899, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), .order, .order⟩),
  (18847805667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847813859, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27437748451, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def codes : List ℕ := ((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ (b48.map Prod.fst)) ++ ((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst)))))
theorem checked : Proved codes := (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (batch_sound ok48)) (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72)))))
theorem complete : (Enum.suffixes 1 33816 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33816) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover30
