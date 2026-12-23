module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover32
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (27609530595, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28683305187, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199465187, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273239779, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346981603, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44789399779, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45863174371, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010658019, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (27609534691, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199469283, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38346952931, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44789403875, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (48010629347, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (27609542883, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199477475, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37273252067, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (38346993891, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44789412067, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48010670307, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36199481571, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (38346997987, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (45863190755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48010674403, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789420259, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (48010678499, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27609544419, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789413603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36199483107, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44789421795, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36199483619, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789418211, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44789422819, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (27607433443, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27607466211, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197368035, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197400803, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36197466339, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44787302627, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44787335395, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (44787433699, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (28681179363, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (37271113955, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order⟩),
  (37271212259, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (45861048547, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (45861179619, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order, .order⟩),
  (29754949859, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934819043, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38344855779, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (38344888547, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (38344954083, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934790371, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934921443, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39418626275, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008560867, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (39418695907, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48008564963, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (48008663267, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (48008573155, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order⟩),
  (49082302691, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (49082405091, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (29754951395, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46934820579, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order⟩),
  (39418627811, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (49082304227, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (39418628323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48008562915, ⟨.order, .order, .order, .order, .order, .order⟩),
  (49082305251, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19000819939, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (19000852707, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (19000885475, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (27590820067, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28664533219, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (36180754659, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37254500579, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38328242403, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (27590821603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36180756707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27605348579, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (27605414115, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (36195283171, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (36195381475, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) .order)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)))⟩),
  (44785217763, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182)))⟩),
  (44785283299, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44785348835, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (36195287267, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x81837c828f928f), .order, .order, .order, .order⟩),
  (36195352803, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36195385571, ⟨(.branch .ac 1 1 .order (.witness 0x87838080919b81)), (.witness 0x86838080909b81), (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44785287395, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (44785352931, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44785225955, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (44785291491, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44785357027, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38342803683, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46932742371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18998722787, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.witness 0x80808180818182) (.branch .ad 1 2 (.witness 0x80808180818182) .order)) .order) (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (18998755555, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (18998788323, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (27588722915, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (27588698339, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (27588731107, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36178657507, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (36178669795, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x7e83857e969681), .order, .order, .order⟩),
  (29736210659, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39399887075, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (18981957859, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18981990627, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), .order, .order⟩),
  (18982023395, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18981994723, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18982027491, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18982031587, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27571929315, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27571966179, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def codes : List ℕ := ((((b0.map Prod.fst) ++ ((b8.map Prod.fst) ++ (b16.map Prod.fst))) ++ (((b24.map Prod.fst) ++ (b32.map Prod.fst)) ++ ((b40.map Prod.fst) ++ (b48.map Prod.fst)))) ++ (((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))) ++ (((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst)))))
theorem checked : Proved codes := (merge (merge (merge (batch_sound ok0) (merge (batch_sound ok8) (batch_sound ok16))) (merge (merge (batch_sound ok24) (batch_sound ok32)) (merge (batch_sound ok40) (batch_sound ok48)))) (merge (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))) (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (batch_sound ok104)))))
theorem complete : (Enum.suffixes 1 33832 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33832) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover32
