module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover29
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (19019596059, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609530651, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683305243, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199465243, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346981659, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (19019600155, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (27609534747, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683276571, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (36199469339, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (37273211163, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (38346952987, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27609542939, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683317531, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (36199477531, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346993947, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199481627, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (37273256219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38346998043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789416219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863190811, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46936932635, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27609544475, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (36199483163, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789417755, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (36199483675, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789418267, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19017498907, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (19017531675, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (27607433499, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27607466267, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27607499035, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197368091, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (36197400859, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (36197433627, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (36197466395, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28681212187, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (37271114011, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (37271146779, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (37271212315, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (29754949915, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (29754986779, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (38344855835, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344888603, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38344921371, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38344954139, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418626331, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48008560923, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (39418663195, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (39418695963, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008597787, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48008630555, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (29754951451, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (39418627867, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008562459, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (39418628379, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48008562971, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (49082304795, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19000819995, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (19000852763, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28664533275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36180756763, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27605348635, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (36195283227, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (36195348763, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (36195381531, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))⟩),
  (36195287323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36195352859, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36195385627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44785221915, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44785287451, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44785320219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38342803739, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (46932738331, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18998722843, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (18998755611, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27588698395, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18981957915, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), .order, .order⟩),
  (18981990683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18981994779, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18982027547, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (27571929371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27571962139, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def codes : List ℕ := ((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ ((b48.map Prod.fst) ++ (b56.map Prod.fst))) ++ ((b64.map Prod.fst) ++ ((b72.map Prod.fst) ++ (b80.map Prod.fst)))))
theorem checked : Proved codes := (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (merge (batch_sound ok48) (batch_sound ok56))) (merge (batch_sound ok64) (merge (batch_sound ok72) (batch_sound ok80)))))
theorem complete : (Enum.suffixes 1 33328 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33328) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover29
