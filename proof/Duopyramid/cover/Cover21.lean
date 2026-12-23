module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover21
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (37004771416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004804184, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078578776, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742189656, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742222424, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47742255192, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742287960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004775512, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47742193752, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742259288, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35931037784, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 .order (.witness 0x7d837d83858fab)), (.branch .ad 1 1 .order (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x7b827b82868fa7) (.witness 0x7d837c83848fab)) (.witness 0x7b827b82868fa8))), .order, .order⟩),
  (37004779608, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x7c827b82868da7), .order, .order⟩),
  (38078521432, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x7c827b82898da8), .order, .order⟩),
  (47742197848, ⟨(.witness 0x80808180818182), .order, (.witness 0x7b827c82898ea5), (.witness 0x7b827c82898ea5), .order, .order⟩),
  (47742230616, ⟨.order, .order, .order, (.branch .bd 1 1 .order (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x7b827b82868fa8) (.witness 0x7c837c838490ab)) (.branch .ab 1 1 (.witness 0x7b827b82868fa8) (.witness 0x7c837c838490ab)))), .order, .order⟩),
  (47742263384, ⟨(.witness 0x80808180818182), .order, (.witness 0x7c827c82878ea6), (.witness 0x7b827c82898ea5), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (47742296152, ⟨(.witness 0x80808180818182), .order, (.witness 0x7b827b828a8ea8), (.witness 0x7c827b82898da7), .order, .order⟩),
  (37004783704, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.witness 0x808081808888a0), (.witness 0x80808180818182), .order, .order⟩),
  (47742201944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742267480, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004787800, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520980568, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594722392, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594755160, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (46668464216, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668529752, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742206040, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742271576, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004808792, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078583384, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742227032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742292568, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (35931038296, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180888893) (.witness 0x7d837e838490ab)))))), (.branch .ad 1 1 (.witness 0x7b8181848790a5) (.branch .ab 1 1 (.witness 0x7c818084878fa7) (.branch .ac 1 1 (.witness 0x7b8280838690a7) (.branch .ad 2 1 (.witness 0x7c8280838490a7) (.branch .ab 2 1 (.witness 0x7c827f838490a8) (.branch .ac 2 1 (.witness 0x7c827f838490a9) (.witness 0x7d837e838490ac))))))), .order, .order⟩),
  (37004780120, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180888893) (.branch .ac 2 1 (.witness 0x80808180888893) (.branch .ab 2 1 (.witness 0x7b8281838291a7) (.witness 0x7d837e838490ab))))))), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180888893) (.branch .ad 2 1 (.witness 0x80808180888893) (.witness 0x7d837e838490ab))))), (.branch .ad 1 1 (.witness 0x7c828184878fa5) (.branch .ab 1 1 (.witness 0x7c828084878fa8) (.branch .ac 1 1 (.witness 0x7c828083868fa8) (.branch .ad 2 1 (.witness 0x7c8280838490a8) (.branch .ab 2 1 (.witness 0x7c827f83848fa9) (.branch .ac 2 1 (.witness 0x7c827f838490aa) (.witness 0x7d837e838490ab))))))), .order, .order⟩),
  (37004812888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x7c818084878fa7), .order, .order⟩),
  (38078521944, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180888893) (.branch .ac 2 1 (.witness 0x80808180888893) (.branch .ab 2 1 (.witness 0x7b8281838291a6) (.witness 0x7d837e838490ab))))))), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180888893) (.witness 0x7d837e83848fab))))) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x7d837e83848fab)))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x7b8181838890a6) (.branch .ab 2 1 (.witness 0x7c828184878fa6) (.branch .ac 1 1 (.witness 0x7c8280838690a7) (.branch .ad 2 1 (.witness 0x7c8280838590a7) (.witness 0x7d837e83848fab))))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x7c828084878fa7) (.witness 0x7d837e83848fab)) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x7d837e83848fab)))), .order, .order⟩),
  (38078587480, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x7c828084898ea7), .order, .order⟩),
  (47742198360, ⟨.order, .order, .order, (.branch .ad 1 1 (.witness 0x7b8181838790a6) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x7b8280838690a7) (.branch .ad 2 1 (.witness 0x7c8280838490a8) (.witness 0x7c837e838490ab))) (.branch .ab 1 1 (.witness 0x7b8280838690a7) (.branch .ad 2 1 (.witness 0x7c8280838490a8) (.branch .ac 2 1 (.witness 0x7c827f838390a9) (.witness 0x7c837e838490ab)))))), .order, .order⟩),
  (47742231128, ⟨(.witness 0x80808180818182), .order, (.witness 0x7b818184878fa6), (.witness 0x7b818084878fa7), .order, .order⟩),
  (47742263896, ⟨(.witness 0x80808180818182), .order, (.witness 0x7c828184878fa6), (.witness 0x7c818184888fa6), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (47742296664, ⟨(.witness 0x80808180818182), .order, (.witness 0x7b8280838a8ea7), (.witness 0x7c828084898ea7), .order, .order⟩),
  (37004816984, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078591576, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742235224, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742300760, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004788312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004821080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38078595672, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (44520981080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594722904, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668464728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742206552, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742239320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742272088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742304856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35931038808, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (37004780632, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004813400, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078522456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078587992, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742198872, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742231640, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742264408, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742297176, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (35931042904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004784728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004817496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078526552, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078592088, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742202968, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742235736, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742268504, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47742301272, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931047000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004788824, ⟨.order, .order, (.witness 0x8084847e898fa4), (.witness 0x8184847e888fa4), .order, .order⟩),
  (37004821592, ⟨.order, .order, (.witness 0x807d80838790a2), (.witness 0x7f7d80838790a1), .order, .order⟩),
  (38078530648, ⟨.order, .order, (.witness 0x8084847e898fa4), (.witness 0x7f83847e898fa5), .order, .order⟩),
  (38078596184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520981592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594723416, ⟨.order, .order, (.witness 0x8084847e898fa4), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8084847e898fa4)))), .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (46668465240, ⟨.order, .order, (.witness 0x8084847e898fa4), (.branch .bd 1 1 .order (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8084847e8990a4)) (.witness 0x7f84847e898fa4))), .order, .order⟩),
  (47742207064, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742239832, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742272600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742305368, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004818008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078592600, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742236248, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (47742301784, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004789336, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004822104, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078596696, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520982104, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594723928, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668465752, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742207576, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (47742240344, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742273112, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742305880, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004789848, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004822616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38078597208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520982616, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594724440, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (45594757208, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668466264, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668531800, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742208088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742240856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742273624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742306392, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742212184, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47742244952, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742277720, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742310488, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35928997976, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x86807c83848eaa))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x86807d83858fab))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (44518998104, ⟨.order, .order, .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37002674264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x857f857e878ea4), (.witness 0x80808180818182), (.witness 0x857f857f888ea2)⟩),
  (37002707032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37002739800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c827b82878da6), (.witness 0x80808180818182), (.witness 0x857f867f878da3)⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (37002772568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c827b82898da7), (.witness 0x80808180818182), (.witness 0x857f867f888da0)⟩),
  (45592739928, ⟨.order, .order, .order, (.witness 0x7b827c82898ea4), (.witness 0x80808180818182), (.witness 0x857e857f898ea4)⟩),
  (37002678360, ⟨.order, .order, (.witness 0x818386818789a8), (.witness 0x857f857f888eaa), .order, .order⟩),
  (45592744024, ⟨.order, .order, .order, (.witness 0x7b827c82898ea5), .order, .order⟩),
  (38076481624, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666481752, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076424280, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b827c82878da5), (.witness 0x857f867f868da1)⟩),
  (46666489944, ⟨.order, .order, .order, (.witness 0x857f857e878ca2), (.witness 0x7b827c82868da5), (.witness 0x7b827b82868ea5)⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (39150223448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b82857e868ca5), (.witness 0x7c82867e888ea5), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740092504, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740125272, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740190808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740223576, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740162136, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740166232, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x867f7c82888da5), (.witness 0x7b82857f8a8fa5), (.witness 0x7b827c82888da5), (.witness 0x867e857f8a8fa5)⟩),
  (47740199000, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b827b82898da7), (.witness 0x7b827b828a8ea8)⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (47740231768, ⟨.order, .order, .order, .order, (.witness 0x7b827c82868da5), (.witness 0x857f857f898fa5)⟩),
  (35928998488, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180888893) (.branch .ad 4 1 (.witness 0x80808180888893) (.witness 0x86807e83848fab)))))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180888893) (.branch .ad 4 1 (.witness 0x80808180888893) (.witness 0x86807e83838fab)))))))), .order, .order⟩),
  (44518998616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37002674776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37002740312, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x857f81838290a7) (.witness 0x86807e83838fab))))))), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x85807e83848fab))), (.branch .ad 1 1 (.witness 0x7c818184888ea6) (.branch .ab 1 1 (.witness 0x7c828084888ea8) (.branch .ac 1 1 (.witness 0x7c828084888ea8) (.witness 0x85807e83848eab)))), .order, .order⟩),
  (45592740440, ⟨.order, .order, .order, (.witness 0x7b8180838a8fa6), .order, .order⟩),
  (37002711640, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c818184888fa5), (.witness 0x80808180818182), (.witness 0x7b818183888fa3)⟩),
  (37002744408, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c818084878fa6), (.witness 0x80808180818182), (.witness 0x7b818184888fa3)⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (37002777176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c828084898ea6), (.witness 0x80808180818182), (.witness 0x7b818184888fa2)⟩),
  (45592744536, ⟨.order, (.witness 0x80808180818182), .order, (.witness 0x7b818184878fa4), (.witness 0x80808180818182), (.witness 0x7b8181838890a4)⟩),
  (38076482136, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x857f81838291a6) (.witness 0x86807e83838fab))))))), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x85807d83858fab)))) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.witness 0x85807e83848fab))))), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x85807d83858fab)))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.witness 0x85807d83848fac))))), .order, .order⟩),
  (46666482264, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38076457560, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b818184888fa4), (.witness 0x7b8181848790a4)⟩),
  (38076490328, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8181838890a6), (.witness 0x7c8280848790a5)⟩),
  (38076523096, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8280838a8ea7), (.witness 0x7c818084898ea5)⟩),
  (46666490456, ⟨(.witness 0x7b8181838890a4), .order, (.witness 0x7b8181838790a2), (.witness 0x7b8181838790a2), (.witness 0x7b8181838790a4), (.witness 0x7b8181838790a4)⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (39150223960, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740093016, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740224088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150228056, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x847e8184898fa4), (.witness 0x847e8184898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740129880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740162648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x847e8184898fa4), (.witness 0x847e8183898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740195416, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740228184, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (39150264920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8280838a8ea7), (.witness 0x7b8280838a8ea7)⟩),
  (47740166744, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x847e8184888fa5), (.witness 0x847e8183898fa5), (.witness 0x7b818184888fa5), (.witness 0x7b818183898fa5)⟩),
  (47740199512, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8180838a8ea7), (.witness 0x7b8180838a8ea6)⟩),
  (47740232280, ⟨.order, .order, .order, .order, (.witness 0x7b818184888fa4), (.witness 0x7b818184898fa4)⟩),
  (47740203608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740236376, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002675288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582847e888fa4), (.witness 0x8681847e878fa2)⟩),
  (37002708056, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x7f7d81838390a6) (.witness 0x7d7d7e838390ab))))))), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x7d7d7e83848faa))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x7d7d7d83848fac))), .order, (.branch .ad 1 1 (.witness 0x8582847e888fa5) (.branch .ac 1 1 (.witness 0x8582847e888fa5) (.branch .ab 1 1 (.witness 0x8582847e878fa5) (.branch .ad 2 1 (.witness 0x7c7e7d83858fa6) (.branch .ac 2 1 (.witness 0x7c7e7d83858fa7) (.branch .ab 2 1 (.witness 0x8482837d848fa8) (.witness 0x7d7e7d83838fa8)))))))⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (37002740824, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582847e888ea4), (.witness 0x8582847e888ea4)⟩),
  (37002773592, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582857e8a8ea7), (.witness 0x8582857e8a8ea7)⟩),
  (45592740952, ⟨(.witness 0x8582847e898fa4), .order, (.witness 0x8582847e888fa4), (.witness 0x8581847e898fa4), (.witness 0x8582847e888ea4), (.witness 0x8582847e878fa4)⟩),
  (37002712152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f81838790a4), (.witness 0x7b7f8083878fa2)⟩),
  (37002744920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8183878fa4), (.witness 0x7b7f8083878fa2)⟩),
  (37002777688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e80838a8ea7), (.witness 0x7b7e80838a8ea7)⟩),
  (45592745048, ⟨(.witness 0x7b7f81838790a1), (.witness 0x7b7f81838790a3), (.witness 0x7b7f80838790a2), (.witness 0x7b7f80838790a1), (.witness 0x7b7f81838790a4), (.witness 0x7b7f8083868fa2)⟩),
  (38076417112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582847e888ea5), (.witness 0x8681847e878fa3)⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (38076449880, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x7d7d8183848fa2) (.witness 0x7d7d7e83838fab)))))), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x7d7d7e83848faa))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.witness 0x7d7d7e83848fab))))), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 2 1 (.witness 0x80808180818182) (.witness 0x7d7d7d83848fab)))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 2 1 (.witness 0x80808180818182) (.witness 0x7d7d7d83848fac))))), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x7d7d7e83848faa))) (.branch .ab 1 1 (.witness 0x8681847e898fa5) (.branch .ac 1 1 (.witness 0x7b7f7c82888fa5) (.branch .ad 2 1 (.witness 0x7b7e7d83868fa5) (.branch .ab 2 1 (.witness 0x7c7e7d83848fa7) (.witness 0x7c7d7d83838fa9))))))⟩),
  (38076482648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582847e888ea4), (.witness 0x7b7f7c82878ea3)⟩),
  (38076515416, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582857e8a8ea7), (.witness 0x8582857e8a8ea7)⟩),
  (46666482776, ⟨(.witness 0x8582847e898fa4), .order, (.witness 0x8581847e898fa4), (.witness 0x8581847e888fa4), (.witness 0x8582847e888ea4), (.witness 0x8681847e898fa5)⟩),
  (38076458072, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076490840, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076523608, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666490968, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (39150191704, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150224472, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8482847e898ea4), (.witness 0x8482847e888fa4)⟩),
  (39150257240, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8582857e8a8ea7), (.witness 0x8582857e8a8ea7)⟩),
  (47740093528, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8184847e888ea5), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8183847e898fa4)) (.witness 0x8183857e878ea5))), (.witness 0x8582837e888ea3), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8482847e898fa4)) (.witness 0x8482857e878ea5)))⟩),
  (47740224600, ⟨.order, .order, .order, .order, (.witness 0x8582847e888fa4), (.branch .ad 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8482847e878fa6))) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8482857e878fa6))))⟩),
  (39150228568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c7e8184878fa2), (.witness 0x7c7e8083888fa4)⟩),
  (47740130392, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x807d81838890a4), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x807d80838990a4))) (.witness 0x7f7d8184888fa4)), (.witness 0x7b7f81838890a4), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7b7e80838990a4))) (.witness 0x7c7e8184888fa4))⟩),
  (47740163160, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c7e8184888fa2), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8083898fa2))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8084888fa5)) (.witness 0x80808180818182)))⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (47740195928, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e80838a8ea7), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8083898fa2))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8084898fa5)) (.witness 0x7c7e80848a8ea7)))⟩),
  (47740228696, ⟨.order, .order, .order, .order, (.witness 0x7c7e81848790a2), (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7c7e80838890a2))) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x7c7e80838690a4))))⟩),
  (39150265432, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740167256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740200024, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740232792, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740204120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740236888, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (38076483160, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (46666483288, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (38076458584, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076491352, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076524120, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666491480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150224984, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (47740094040, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (47740225112, ⟨.order, .order, .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (39150229080, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740130904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740163672, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740196440, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740229208, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150265944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740167768, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (47740200536, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740233304, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740204632, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740237400, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150225496, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740094552, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740127320, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740192856, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (47740225624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150229592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740131416, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740164184, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740196952, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740229720, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150266456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740135512, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (47740168280, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740201048, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740233816, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740139608, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740172376, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740205144, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740237912, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813869144, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (48813901912, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813934680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813967448, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813971544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813975640, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813979736, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18732417112, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28396093528, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (18732417624, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28396094040, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18732418136, ⟨.order, .order, .order, (.branch .ad 1 1 (.witness 0x7b7f80838790a3) (.branch .ab 1 1 (.witness 0x7b7e7f838890a2) (.witness 0x8582847e888fa4))), .order, .order⟩),
  (28396094552, ⟨.order, .order, (.witness 0x8681847e898fa4), (.witness 0x8681847e898fa4), .order, .order⟩),
  (28396095064, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35912321112, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36986062936, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38059804760, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (35926843480, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x7d837d83858eab))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x7d837d83858fac))), (.branch .ad 1 1 .order (.witness 0x7b827c82878ea4)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x7c827b82878fa4)))⟩),
  (35926876248, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 2 1 (.witness 0x80808180818182) (.witness 0x7e837e83848fab))))), (.branch .ad 1 1 (.witness 0x7c828184878fa5) (.branch .ab 1 1 (.witness 0x7c828084878fa6) (.branch .ac 1 1 (.witness 0x7c828084878fa5) (.witness 0x7d837e83848faa)))), .order, .order⟩),
  (35926909016, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c828184888fa4), (.witness 0x7b827c82898fa5), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7c827f83888fa4) (.witness 0x7c827c82888fa4)) (.witness 0x7c827b82888ea4)))⟩),
  (35926941784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8280838a8ea7), (.witness 0x7b827b828a8ea6), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7c827f83888fa4) (.witness 0x7c827c82898fa4)) (.witness 0x7c827b828a8ea7)))⟩),
  (44516909144, ⟨.order, .order, .order, (.branch .ad 1 1 (.witness 0x7c8181838890a4) (.branch .ac 1 1 (.witness 0x7c8280838690a4) .order)), (.witness 0x7b827c82898fa5), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x7c827c82878fa4)))⟩),
  (35926913112, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x808081808888a0)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (44516913240, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (35926917208, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (44516786264, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516819032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516851800, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516884568, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516917336, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000589400, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37000654936, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x808081808888a0), (.witness 0x80808180818182)⟩),
  (45590655064, ⟨(.witness 0x808081808888a0), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x808081808888a0), (.witness 0x80808180818182)⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (37000593496, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000659032, ⟨.order, .order, (.witness 0x857e7c82898fa4), (.witness 0x847e7c82898ea4), .order, .order⟩),
  (45590528088, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590560856, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590593624, ⟨.order, .order, (.witness 0x857e7c82898fa4), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x857e7c82888fa3)))), .order, .order⟩),
  (45590626392, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45590659160, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000622680, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (37000655448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000688216, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590655576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000594008, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000626776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37000659544, ⟨.order, .order, (.witness 0x847e8083888fa2), (.witness 0x847e8083888fa3), .order, .order⟩),
  (37000692312, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38074400856, ⟨.order, .order, (.witness 0x857e7c82898fa4), (.witness 0x847e7c82888ea4), .order, .order⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (46664269912, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46664302680, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46664335448, ⟨.order, .order, (.witness 0x857e7c82898fa4), (.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x857e7c82898fa3)))), .order, .order⟩),
  (46664368216, ⟨.order, .order, (.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (46664400984, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38074336344, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38074369112, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38074401880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (38074434648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18730319960, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18730324056, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27320262744, ⟨.order, .order, .order, .order, .order, .order⟩),
  (19804065880, ⟨.order, .order, .order, (.witness 0x7b7e80838a8ea7), .order, (.witness 0x7b827c82898ea7)⟩),
  (28393996376, ⟨.order, .order, .order, (.witness 0x8681847e878ea2), .order, (.witness 0x80808180818182)⟩),
  (28394004568, ⟨.order, .order, (.witness 0x7a817c82898fa4), (.witness 0x7a817c82888fa4), .order, (.witness 0x7b827c82888fa4)⟩),
  (28393996888, ⟨.order, .order, .order, (.witness 0x8582847e898ea6), .order, (.witness 0x80808180888896)⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (29467746392, ⟨.order, .order, (.witness 0x7a827c82898fa4), (.witness 0x7a817c828890a5), .order, (.witness 0x7b827c82898fa5)⟩),
  (18713555032, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (18713559128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28377235544, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))))) ++ ((((b72.map Prod.fst) ++ (b80.map Prod.fst)) ++ ((b88.map Prod.fst) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst)))) ++ (((b112.map Prod.fst) ++ (b120.map Prod.fst)) ++ ((b128.map Prod.fst) ++ ((b136.map Prod.fst) ++ (b144.map Prod.fst)))))) ++ (((((b152.map Prod.fst) ++ (b160.map Prod.fst)) ++ ((b168.map Prod.fst) ++ ((b176.map Prod.fst) ++ (b184.map Prod.fst)))) ++ (((b192.map Prod.fst) ++ (b200.map Prod.fst)) ++ ((b208.map Prod.fst) ++ ((b216.map Prod.fst) ++ (b224.map Prod.fst))))) ++ ((((b232.map Prod.fst) ++ (b240.map Prod.fst)) ++ ((b248.map Prod.fst) ++ ((b256.map Prod.fst) ++ (b264.map Prod.fst)))) ++ (((b272.map Prod.fst) ++ (b280.map Prod.fst)) ++ ((b288.map Prod.fst) ++ ((b296.map Prod.fst) ++ (b304.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))))) (merge (merge (merge (batch_sound ok72) (batch_sound ok80)) (merge (batch_sound ok88) (merge (batch_sound ok96) (batch_sound ok104)))) (merge (merge (batch_sound ok112) (batch_sound ok120)) (merge (batch_sound ok128) (merge (batch_sound ok136) (batch_sound ok144)))))) (merge (merge (merge (merge (batch_sound ok152) (batch_sound ok160)) (merge (batch_sound ok168) (merge (batch_sound ok176) (batch_sound ok184)))) (merge (merge (batch_sound ok192) (batch_sound ok200)) (merge (batch_sound ok208) (merge (batch_sound ok216) (batch_sound ok224))))) (merge (merge (merge (batch_sound ok232) (batch_sound ok240)) (merge (batch_sound ok248) (merge (batch_sound ok256) (batch_sound ok264)))) (merge (merge (batch_sound ok272) (batch_sound ok280)) (merge (batch_sound ok288) (merge (batch_sound ok296) (batch_sound ok304)))))))
theorem complete : (Enum.suffixes 1 4618 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4618) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover21
