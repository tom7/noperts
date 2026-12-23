module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover20
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (37004804120, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742222360, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004775448, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004808216, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078582808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742193688, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47742226456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742259224, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47742291992, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004816408, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742234648, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004820504, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520980504, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594755096, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668496920, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742238744, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (37004775960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004808728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078583320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742194200, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742226968, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742259736, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742292504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931038232, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (37004812824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078554648, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742231064, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004784152, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004816920, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078591512, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742202392, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742235160, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (47742267928, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742300696, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004788248, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004821016, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078595608, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520981016, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594722840, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594755608, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (46668497432, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668530200, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742206488, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47742239256, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742272024, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742304792, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004817944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742236184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (37004822040, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520982040, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594756632, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668498456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742240280, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004822552, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520982552, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594757144, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (46668498968, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742240792, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742244888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35928997912, ⟨.order, .order, (.witness 0x828381838491a0), (.witness 0x82837f848591a0), .order, .order⟩),
  (44518998040, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (37002678296, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37002711064, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002776600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (45592743960, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076485656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666485784, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740125208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150227480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740129304, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740194840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740227608, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (35928998424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44518998552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002674712, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37002707480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002740248, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002773016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592740376, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002678808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (37002711576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002744344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002777112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592744472, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076486168, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666486296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076424728, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076457496, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (38076490264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076523032, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666490392, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150223896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740092952, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (47740125720, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740158488, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740191256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (47740224024, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150227992, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740129816, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740195352, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740228120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150264856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740166680, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740199448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (47740232216, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740203544, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740236312, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076487192, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666487320, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740126744, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150229016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740130840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47740196376, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740229144, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740127256, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150229528, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740098584, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740131352, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740196888, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740229656, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (47740139544, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813869080, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48813905944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813938712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813971480, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18732417048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28396097560, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18732417560, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (28396098072, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28396099096, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35912321048, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36986066968, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38059808792, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35926913048, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44516913176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (35926917144, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (44516786200, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44516818968, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44516851736, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44516884504, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44516917272, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37000589848, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000622616, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000688152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (45590655512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000593944, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000626712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000692248, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590528536, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590561304, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590626840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590659608, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (38074401304, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664270360, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664303128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664335896, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664368664, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664401432, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18730319896, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (18730323992, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (27320262680, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (28394000920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29467746840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18713554968, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18713559064, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28377235992, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def codes : List ℕ := (((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ (b48.map Prod.fst)) ++ ((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))))) ++ ((((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ ((b104.map Prod.fst) ++ (b112.map Prod.fst)))) ++ (((b120.map Prod.fst) ++ ((b128.map Prod.fst) ++ (b136.map Prod.fst))) ++ ((b144.map Prod.fst) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst))))))
theorem checked : Proved codes := (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (batch_sound ok48)) (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))))) (merge (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (merge (batch_sound ok104) (batch_sound ok112)))) (merge (merge (batch_sound ok120) (merge (batch_sound ok128) (batch_sound ok136))) (merge (batch_sound ok144) (merge (batch_sound ok152) (batch_sound ok160))))))
theorem complete : (Enum.suffixes 1 4617 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4617) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover20
