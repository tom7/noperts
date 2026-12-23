module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover17
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (37004771336, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078578696, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742189576, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742287880, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004808200, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 2 1 (.witness 0x80808180818182) (.branch .ac 1 2 (.branch .bc 1 2 (.witness 0x86808680858fac) (.witness 0x848284828490a6)) (.witness 0x80808180818182))) (.witness 0x80808180818182)) (.witness 0x80808180818182))), .order, (.branch .ad 1 1 (.branch .bd 1 1 .order (.branch .ab 1 2 (.witness 0x86808680848dab) (.branch .ac 1 2 (.witness 0x86808680858eab) (.witness 0x80808180818182)))) (.branch .ac 1 1 (.branch .bd 2 1 (.branch .cd 2 1 (.witness 0x80808180818182) (.witness 0x86808680858fab)) (.witness 0x86808680848daa)) (.witness 0x80808180818182))), (.witness 0x80808180818182), .order, .order⟩),
  (47742226440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742259208, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 (.branch .cd 1 2 .order (.witness 0x86808680858fac)) (.witness 0x86808680838dad))), .order, (.witness 0x80808180888893), (.witness 0x80808180818182), .order, .order⟩),
  (35931037704, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x7c82857e868fa8) (.branch .ac 1 2 (.branch .bc 1 2 (.branch .cd 2 1 (.witness 0x7c82867f848fa9) (.witness 0x7d838680828fac)) (.witness 0x7c82867f848fa9)) (.witness 0x7c82867f838da7))) (.witness 0x7c82857e868fa8)) (.witness 0x7d838680858eac)), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.branch .cd 1 1 (.witness 0x7b82857f868ea8) (.branch .ac 1 2 (.branch .bc 1 2 (.branch .cd 2 1 (.witness 0x7c82857f838ea9) (.witness 0x7d838680828fab)) (.witness 0x7c83857f838da9)) (.witness 0x7c82857f848da8))) (.witness 0x7c838680838daa)) (.witness 0x7d838580828cab)), (.witness 0x7b82857e878ea8), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (37004779528, ⟨(.witness 0x7c82867e878ea8), .order, (.witness 0x7b82857e868da8), (.witness 0x7b82857e868da8), .order, .order⟩),
  (37004812296, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7c82867f878ea8) (.branch .bd 1 1 (.witness 0x7c82857f878fa8) (.branch .bc 2 1 (.witness 0x7d82867f848eaa) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x7c82867f848faa) (.witness 0x7d838680828fab)) (.witness 0x7c82867f848eaa))))) (.witness 0x7e838680838dac)), .order, (.witness 0x7b82857e868da8), (.witness 0x7b82857e878ea8), .order, .order⟩),
  (38078554120, ⟨(.branch .ad 1 1 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x7c82857f878ea8) (.branch .bc 2 1 (.witness 0x7d82867f858da9) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x7d82867f838faa) (.witness 0x7d838680828fac)) (.witness 0x7d82867f848daa)))) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7e838680848eab))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7e838680838cab)) (.witness 0x7e838680828bac))), .order, (.witness 0x7b82857e898da8), (.witness 0x7b82857e878da8), .order, .order⟩),
  (38078586888, ⟨(.witness 0x7c82857e898da8), .order, (.witness 0x7b82857e898da8), (.witness 0x7b82857e868da8), .order, .order⟩),
  (47742197768, ⟨(.witness 0x7c82857e868ea8), .order, (.witness 0x7b82857e868ea8), (.witness 0x7b82857e868da8), .order, .order⟩),
  (47742230536, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x7b82857f868fa8) (.branch .bc 2 1 (.witness 0x7c82867f838fa9) (.branch .ab 1 4 (.branch .bd 2 1 (.witness 0x7c82867f8390aa) (.witness 0x7d8386808290ab)) (.witness 0x7c82867f838fa9)))) (.branch .bc 1 1 (.witness 0x7b82857f868fa8) (.branch .bd 2 1 (.witness 0x7c82867f838fa9) (.branch .ab 1 4 (.branch .bc 2 1 (.witness 0x7c82867f8390aa) (.witness 0x7d838680828fab)) (.witness 0x7c82867f838fa9))))) (.branch .bc 1 1 (.witness 0x7b82857f868fa8) (.branch .ad 2 1 (.branch .bc 2 1 (.witness 0x7c82857f838fa9) (.witness 0x7d838680828fab)) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c82857f848fa9) (.witness 0x7c838580828daa)) (.witness 0x7c82857f848ea9))))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x7b82857f868fa8) (.branch .ab 1 2 (.branch .bc 4 1 (.witness 0x7c82857f848fa9) (.branch .bd 2 1 (.witness 0x7c82867f848faa) (.witness 0x7d838680828faa))) (.witness 0x7c83857f838da9))) (.witness 0x7d838580838eab)) (.witness 0x7d838580838cab))), .order, (.witness 0x7b82857f868ea8), (.witness 0x7b82857e878ea8), .order, .order⟩),
  (47742263304, ⟨(.witness 0x7c82867f878ea8), .order, (.witness 0x7b82857f868ea8), (.witness 0x7b82857e868da8), .order, .order⟩),
  (47742296072, ⟨(.witness 0x7b82857e8a8ea8), .order, (.witness 0x7b82857e868da8), (.witness 0x7b82857e868da8), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (37004783624, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x8080818088889b), .order, .order⟩),
  (38078590984, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x8080818088889b), .order, .order⟩),
  (47742201864, ⟨(.witness 0x80808180818182), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (47742300168, ⟨(.witness 0x80808180818182), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37004787720, ⟨.order, .order, (.witness 0x7c827b82868da5), (.witness 0x80808180818182), .order, .order⟩),
  (37004820488, ⟨.order, .order, (.witness 0x7c827b82898da6), (.witness 0x8080818088889c), .order, .order⟩),
  (38078595080, ⟨(.witness 0x7c827b82868da5), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (44520980488, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (45594755080, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x7b827c828a8fa6) (.witness 0x857e857f878da8)), (.witness 0x877e8080898fa8), .order, .order⟩),
  (46668496904, ⟨.order, .order, (.branch .bd 1 1 .order (.witness 0x877f8380868faa)), (.witness 0x877e8080898fa8), .order, .order⟩),
  (47742205960, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742238728, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742271496, ⟨(.witness 0x7b827c828a8fa5), .order, (.witness 0x80808180818182), (.witness 0x8080818088889b), .order, .order⟩),
  (47742304264, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37004775944, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004808712, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (38078583304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742194184, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742226952, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742259720, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742292488, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931038216, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7b828582868fa8) (.branch .bd 1 1 (.witness 0x7b828582868fa8) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c828681848fa9) (.branch .bd 2 1 (.witness 0x7c828581848faa) (.witness 0x7d838680828fac))) (.witness 0x7b828581838da9)))) (.witness 0x7d838680858eac)), .order, (.witness 0x7b828582868da8), (.witness 0x7b828482878da8), .order, .order⟩),
  (37004812808, ⟨(.witness 0x7c828582878ea8), .order, (.witness 0x7b828582868da8), (.witness 0x7b828582868da8), .order, .order⟩),
  (38078554632, ⟨(.witness 0x7c828582898da8), .order, (.witness 0x7b828582898da8), (.witness 0x7b828582868da8), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (47742198280, ⟨(.branch .ac 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7b828582868fa8) (.branch .bc 2 1 (.witness 0x7c828581838fa9) (.branch .ab 1 4 (.branch .bd 2 1 (.witness 0x7c8286818390aa) (.witness 0x7d8386808290ac)) (.witness 0x7c828581838fa9)))) (.witness 0x7d838680838eac)) (.branch .bc 1 1 (.witness 0x7b828582868fa8) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x7c828581838fa9) (.branch .bc 2 1 (.witness 0x7c828581848faa) (.witness 0x7d838680828fac))) (.witness 0x7b828581838daa)))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x7b828582868ea9) (.branch .ab 1 2 (.branch .bc 4 1 (.witness 0x7c828581848faa) (.branch .bd 2 1 (.witness 0x7c828581848faa) (.witness 0x7d838680828fac))) (.witness 0x7b828581838daa))) (.witness 0x7d838680838eac)) (.witness 0x7d838680838dac))), .order, (.witness 0x7b828582868ea8), (.witness 0x7b828582878ea8), .order, .order⟩),
  (47742231048, ⟨(.witness 0x7b818582868ea8), .order, (.witness 0x7b828582868da8), (.witness 0x7b828582868da8), .order, .order⟩),
  (47742263816, ⟨(.witness 0x7c828582868ea8), .order, (.witness 0x7b828582868da8), (.witness 0x7b828582868da9), .order, .order⟩),
  (47742296584, ⟨(.witness 0x7b8285828a8ea8), .order, (.witness 0x7b828582868da8), (.witness 0x7b828582868da8), .order, .order⟩),
  (37004816904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742235144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742267912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004821000, ⟨(.witness 0x847e8482898fa4), .order, (.witness 0x847e8482888ea4), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (44520981000, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594722824, ⟨.order, .order, (.witness 0x857e84828a8fa6), (.witness 0x80808180818182), .order, .order⟩),
  (45594755592, ⟨(.witness 0x857e8482898fa4), .order, (.witness 0x857e8482888ea4), (.witness 0x80808180818182), .order, .order⟩),
  (46668497416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668530184, ⟨(.witness 0x857e84828a8fa5), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742239240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742272008, ⟨(.witness 0x857e84828a8fa5), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931038728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (37004780552, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004813320, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078555144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078587912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742198792, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742231560, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742264328, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742297096, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (35931042824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004784648, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004817416, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078559240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078592008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742202888, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742235656, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742268424, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47742301192, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35931046920, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7f7d85818890a5) (.witness 0x81837b818890a5)) (.branch .bc 1 1 (.witness 0x7f7c8481888fa5) (.witness 0x81847b81888fa6))), .order, (.witness 0x807c8482878fa6), (.witness 0x80808180818182), .order, .order⟩),
  (37004788744, ⟨(.witness 0x80847c81878fa4), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004821512, ⟨(.witness 0x807c8481878fa4), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078563336, ⟨(.witness 0x817d8581898fa5), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078596104, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520981512, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7f7c8581898fa4)) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x81847b81898fa4))) (.branch .bc 1 1 (.witness 0x7f7c8481888fa4) (.witness 0x81847c81888fa5))), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807c8481898fa4)) (.witness 0x807c8481888ea4)) (.witness 0x807c8482888ea6)), (.witness 0x80808180818182), .order, .order⟩),
  (45594756104, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807c8581888fa5))) (.witness 0x817c8481878ea5)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (46668497928, ⟨(.branch .ad 1 1 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807c8581898fa4)) (.witness 0x817c8581888fa4)) (.witness 0x817d8581898fa6)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742206984, ⟨(.branch .ac 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x81847b818990a4)) (.witness 0x81847b81888fa4)) (.witness 0x81837b818890a5)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80847b81898fa4)) (.witness 0x81847c81888fa4)) (.witness 0x80847c81888fa6))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742239752, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7f7c8581898fa4)) (.witness 0x7f7c8581888fa4)) (.witness 0x7f7c8481888fa4)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807c8481898fa5)) (.witness 0x807c8481888fa5)) (.witness 0x807c8482878fa7))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742272520, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742305288, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004785160, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078592520, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742203400, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (47742301704, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004789256, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (37004822024, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078596616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520982024, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)), .order, (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, .order⟩),
  (45594756616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668498440, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742207496, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (47742240264, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742273032, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742305800, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004789768, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004822536, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078597128, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520982536, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594724360, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (45594757128, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668498952, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (46668531720, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742208008, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742240776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742273544, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742306312, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47742212104, ⟨.order, .order, .order, (.witness 0x8080818088889b), .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47742244872, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742277640, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742310408, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35928997896, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x86808680858fab)) (.witness 0x85808680848daa)), (.witness 0x80808180888893), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x86808680838dab)) (.witness 0x86808680828cab)), (.witness 0x808081808888a0), (.witness 0x80808180888893), (.branch .ad 1 1 .order (.witness 0x80808180888894))⟩),
  (44518998024, ⟨.order, (.witness 0x80808180818182), .order, (.branch .ac 1 1 (.witness 0x80808180888896) .order), (.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180888896))⟩),
  (37002674184, ⟨(.witness 0x847f7b82878ea1), (.witness 0x857f7b82878ea0), (.witness 0x7b81857e878da5), (.witness 0x857e7b82868da6), (.witness 0x857f7b82878fa1), (.witness 0x857f7c82868da3)⟩),
  (37002739720, ⟨(.witness 0x7c82867e878da7), (.witness 0x847f7a82878da3), (.witness 0x7b82857e878da8), (.witness 0x7b82857e868da8), (.witness 0x857f7b82878ea2), (.witness 0x857e7b82868da7)⟩),
  (37002772488, ⟨(.witness 0x7b82857e898da4), (.witness 0x847f7b82888ea1), (.witness 0x7b82857e898da7), (.witness 0x7b82857e878da8), (.witness 0x857f7b82878ea2), (.witness 0x857e7b82868ea6)⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (45592739848, ⟨(.witness 0x857f7b82868fa1), (.witness 0x857f7b82878fa1), (.witness 0x7b82857e868ea7), (.witness 0x857f7c82868ea5), (.witness 0x857f7b82878fa2), (.witness 0x857e7b82868ea6)⟩),
  (37002711048, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.branch .ac 1 2 (.branch .bc 1 2 (.witness 0x7e838680838fac) (.witness 0x818384828490a6)) (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7b82857f878fa8) (.branch .ac 1 4 (.branch .bc 1 2 (.branch .cd 2 1 (.witness 0x7c82857f848faa) (.witness 0x7d838680838fab)) (.witness 0x7c82857f858faa)) (.witness 0x7c83857f858ea9))) (.witness 0x7d838580848eab)) (.witness 0x7d838580838cab)) (.branch .ac 1 1 (.witness 0x7e838680848daa) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x7b82857f878da8) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x7b82857f878da8) (.witness 0x80808180818182))⟩),
  (37002743816, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7c82867e888da8) (.branch .bd 1 1 (.witness 0x7c82867e888da9) (.witness 0x85808680838eac))) (.witness 0x85808680848dac)), (.branch .ac 1 1 .order (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x7c82867e878ea8) (.witness 0x85808680848dac)) (.witness 0x85808680838dac)) (.witness 0x85808680838bac))), (.witness 0x7b82857e878da8), (.witness 0x7b82857e868da8), (.branch .ac 1 1 .order (.witness 0x7b82857e878ea8)), (.witness 0x7b82857f878da8)⟩),
  (45592743944, ⟨(.branch .ad 1 1 (.witness 0x7c82857e898da8) .order), .order, (.branch .ad 1 1 (.witness 0x7b82857f868ea8) (.witness 0x7b82857f878da8)), (.branch .ad 1 1 (.witness 0x7b82857f868ea8) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180888896)), (.branch .ad 1 1 (.witness 0x7b82857f878da8) (.witness 0x80808180818182))⟩),
  (38076485640, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680848eac))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x85808680848dac)) (.witness 0x85808680838dac))), (.branch .ac 1 1 .order (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180888891) (.witness 0x85808680848eac)) (.witness 0x85808680838dac))), (.witness 0x7c838580878caa), (.witness 0x7b838480878caa), (.branch .ac 1 1 .order (.witness 0x7c838580868faa)), (.witness 0x7b838380868da9)⟩),
  (46666485768, ⟨(.branch .ad 1 1 (.witness 0x80808180888896) .order), .order, (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x7b838380868ea9)), (.branch .ad 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .ad 1 1 .order (.witness 0x80808180888896)), (.branch .ad 1 1 (.witness 0x7b838380868ea9) (.witness 0x8080818088889b))⟩),
  (38076424200, ⟨(.witness 0x80808180818182), (.witness 0x7c81857e868ea6), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x7b82857e868fa7), (.witness 0x8080818088889b)⟩),
  (38076489736, ⟨(.witness 0x80808180818182), (.witness 0x7c82857e888ea3), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x7b82857f878ea8), (.witness 0x8080818088889b)⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (38076522504, ⟨(.witness 0x80808180818182), (.witness 0x7c82857e898da8), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x7b82857f878ea8), (.witness 0x8080818088889b)⟩),
  (46666489864, ⟨(.witness 0x7b82857e868fa7), (.witness 0x7b82857e878fa2), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x7b82847e878fa3), (.witness 0x8080818088889b)⟩),
  (39150223368, ⟨(.witness 0x7c827b82878ea7), (.witness 0x80808180818182), (.witness 0x7c827b82898ea5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740092424, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x8080818088889b)⟩),
  (47740157960, ⟨(.witness 0x7c827b828a8fa5), (.witness 0x80808180818182), (.witness 0x7b827c828a8fa5), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x8080818088889b)⟩),
  (47740190728, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x8080818088889b)⟩),
  (47740223496, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x8080818088889b)⟩),
  (39150227464, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x857f857f878fa8) (.branch .bd 2 1 (.witness 0x867f857f848eaa) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x867f867f848faa) (.witness 0x86808680828eab)) (.witness 0x867f857f848eaa)))) (.witness 0x86808580828cac))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x86808680838cac))), (.witness 0x7b827b82898da8), (.witness 0x80808180888899), (.branch .ad 1 1 .order (.witness 0x80808180888896)), (.witness 0x8080818088889c)⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (47740129288, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x8080818088889b))⟩),
  (47740227592, ⟨.order, .order, .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180888896)), (.branch .ad 1 1 .order (.witness 0x8080818088889b))⟩),
  (39150264328, ⟨(.witness 0x80808180818182), (.witness 0x7b82857e898da8), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x7b82857e878ea8), (.witness 0x80808180818182)⟩),
  (47740166152, ⟨(.witness 0x7b827b828a8ea6), (.witness 0x857e7b828a8ea6), (.witness 0x7b827c828a8ea6), (.witness 0x8080818088889b), (.witness 0x857e7c82898fa6), (.witness 0x8080818088889b)⟩),
  (47740198920, ⟨(.witness 0x80808180818182), (.witness 0x857e7b828a8ea6), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x857e7c82898fa6), (.witness 0x8080818088889b)⟩),
  (47740231688, ⟨(.witness 0x857f7b82898fa6), (.witness 0x857f7b82898fa5), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x857e7c82898fa6), (.witness 0x8080818088889b)⟩),
  (47740203016, ⟨(.witness 0x80808180888893), (.witness 0x80808180888893), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (47740235784, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (35928998408, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680858fab)) (.witness 0x85808680848daa)), (.branch .ac 1 1 .order (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x86808680858fab)) (.witness 0x86808680848dab))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44518998536, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002707464, ⟨(.witness 0x7c818582898da3), (.branch .ac 1 1 .order (.witness 0x7b828582898ea4)), (.witness 0x7b818582878da6), (.witness 0x7b828582878da7), (.witness 0x7b8285828a8fa6), (.witness 0x7b818482888da6)⟩),
  (45592740360, ⟨(.witness 0x7b8185828a8ea7), (.witness 0x7b8285828a8ea6), (.witness 0x7b818482898da6), (.witness 0x7b828582898da6), (.witness 0x7b8285828a8ea6), (.witness 0x7b818482878da7)⟩),
  (37002678792, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x7b818582868fa7) (.branch .bc 1 2 (.branch .ac 1 4 (.branch .cd 2 1 (.witness 0x7c828581838faa) (.branch .bc 1 4 (.branch .ac 1 8 (.witness 0x7d8386808290ac) (.witness 0x7c828681828fab)) (.witness 0x7c828581828fab))) (.witness 0x7c828581848fa9)) (.witness 0x7b828582858fa7))) (.witness 0x7b818482868fa4)) (.branch .bc 1 1 (.branch .ac 1 2 (.branch .cd 2 1 (.witness 0x80808180818182) (.branch .bc 1 2 (.branch .ac 1 4 (.branch .cd 4 1 (.witness 0x7c828581828faa) (.branch .bc 1 4 (.branch .ac 1 8 (.witness 0x7d8386808290ad) (.witness 0x7c828681828fac)) (.witness 0x7c828581828fac))) (.witness 0x7b828582828fa9)) (.witness 0x7b8184828590a5))) (.witness 0x80808180818182)) (.witness 0x80808180818182))) (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 2 1 (.witness 0x80808180818182) (.branch .ac 1 2 (.branch .bc 1 2 (.branch .cd 4 1 (.witness 0x7b828582818eaa) (.witness 0x7c838680838fac)) (.witness 0x7b8184828490a6)) (.witness 0x80808180818182))) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.witness 0x7b818482888fa3), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x7b828582868ea8) (.branch .bc 1 2 (.branch .ac 1 4 (.branch .cd 2 1 (.witness 0x7c828581838eab) (.witness 0x7d838680828fac)) (.witness 0x7b828581838eaa)) (.witness 0x7b828581848ea9))) (.witness 0x7b818482868ea6)) (.witness 0x7d838680848eac)) (.branch .ac 1 1 (.witness 0x7d838680848eaa) (.witness 0x80808180818182))), (.witness 0x7a818482878da6), (.witness 0x7a818482888fa3), (.witness 0x7a818482888ea3)⟩),
  (37002711560, ⟨(.witness 0x7c818682868c9e), (.witness 0x7b818582878ea0), (.witness 0x7b818582868ba2), (.witness 0x7b828582878da4), (.witness 0x7a818482888ea0), (.witness 0x7a818482878da2)⟩),
  (37002744328, ⟨(.witness 0x7c818582878da7), (.witness 0x7b818582878da3), (.witness 0x7b828582868da8), (.witness 0x7b828582868da7), (.witness 0x7a818482878ea3), (.witness 0x7a818482878da4)⟩),
  (37002777096, ⟨(.witness 0x7b828582898da3), (.witness 0x7b818582888da1), (.witness 0x7b828582898da7), (.witness 0x7b828582878da6), (.witness 0x7b818482888ea1), (.witness 0x7a818482878da3)⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (45592744456, ⟨(.witness 0x7b818582878fa3), (.witness 0x7b818582878fa1), (.witness 0x7b818482878ea6), (.witness 0x7b828482868da6), (.witness 0x7a818482878ea1), (.witness 0x7a818482878da3)⟩),
  (38076486152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666486280, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076457480, ⟨(.witness 0x80808180818182), (.witness 0x7b818582868da5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b828482878ea7), (.witness 0x80808180818182)⟩),
  (46666490376, ⟨(.witness 0x7b828582868fa5), (.witness 0x7b818582868fa2), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b828482868ea7), (.witness 0x80808180818182)⟩),
  (47740125704, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740158472, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x857e8582898fa6) (.branch .bd 1 1 (.witness 0x857e8582898fa6) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x857f8581848eaa) (.branch .bd 2 1 (.witness 0x857f8582858ea9) (.witness 0x86808680838fac))) (.witness 0x857e8582848da9)))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x857e8482868ea8) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x857f8581848eaa) (.branch .bc 2 1 (.witness 0x857f8581838eab) (.witness 0x86808680838fac))) (.witness 0x857f8581858eaa))) (.witness 0x86808580848dac))), (.branch .ac 1 1 .order (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .cd 1 1 (.branch .bd 2 1 (.witness 0x8080818088889d) (.witness 0x86808680848fac)) (.witness 0x86808680848eac)) (.witness 0x80808180888892))) (.witness 0x86808680848dac))), (.witness 0x857e84828a8fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150227976, ⟨(.witness 0x847e8582878ea6), (.witness 0x80808180818182), (.witness 0x857e8482878da7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (47740129800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740195336, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740228104, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740166664, ⟨(.witness 0x857e84828a8ea6), (.witness 0x7b818582898fa6), (.witness 0x857e84828a8ea6), (.witness 0x80808180818182), (.witness 0x7a818482898fa6), (.witness 0x80808180818182)⟩),
  (47740199432, ⟨(.witness 0x80808180818182), (.witness 0x7b8285828a8ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a818482898fa6), (.witness 0x80808180818182)⟩),
  (47740232200, ⟨(.witness 0x7b8185828a8fa5), (.witness 0x7b818482898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a818482898fa6), (.witness 0x80808180818182)⟩),
  (37002675208, ⟨(.witness 0x80808180818182), (.witness 0x85817b82868ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81878ea6), (.witness 0x80808180818182)⟩),
  (37002740744, ⟨(.witness 0x80808180818182), (.witness 0x84827b81878ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81868da6), (.witness 0x80808180818182)⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (37002773512, ⟨(.witness 0x80808180818182), (.witness 0x85827b82898da7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81878ea7), (.witness 0x80808180818182)⟩),
  (45592740872, ⟨(.witness 0x85817b81868ea4), (.witness 0x85817b81878fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81868da6), (.witness 0x80808180818182)⟩),
  (37002679304, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838eaa)) (.witness 0x7d7e8680838eac)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x7b7f8581878ea5) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x7b7e8581868fa7) (.branch .bd 2 1 (.witness 0x7c7e8680848ea7) (.branch .ab 1 4 (.branch .bc 2 1 (.witness 0x7c7e8681848fa9) (.witness 0x7d7d8680828fab)) (.witness 0x7c7e8681848fa9)))) (.witness 0x7b7e8581868ea6))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7b7e8581868ea7) (.branch .bd 2 1 (.witness 0x7b7e8581848ca7) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c7e8681838eaa) (.witness 0x7d7d8680838fab)) (.witness 0x7b7e8581838da9)))) (.witness 0x7d7d8680838dab))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7e8482878ea7), (.witness 0x80808180818182)⟩),
  (37002712072, ⟨(.witness 0x80808180818182), (.witness 0x7b7f8582868da6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8482878ea6), (.witness 0x80808180818182)⟩),
  (37002744840, ⟨(.witness 0x80808180818182), (.witness 0x7b7e8582878ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8582878ea7), (.witness 0x80808180818182)⟩),
  (37002777608, ⟨(.witness 0x80808180818182), (.witness 0x7b7e8582898da7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8582878ea7), (.witness 0x80808180818182)⟩),
  (45592744968, ⟨(.witness 0x7b7f8581868ea4), (.witness 0x7a7f8581878ea4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8582868ea7), (.witness 0x80808180818182)⟩),
  (38076421128, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838fac))) (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180888893) (.witness 0x7d7e8680838eac)) (.witness 0x80808180888893))), (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7a7f8581888fa6) (.branch .bd 1 1 (.witness 0x7a7f8581888fa5) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c7e8681848fa9) (.witness 0x7d7d8680848fac)) (.witness 0x7b7e8581848da9)))) (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180888893) (.witness 0x7d7d8680848fab)) (.witness 0x80808180888893))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7f8581898fa6), (.witness 0x80808180818182)⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (38076453896, ⟨(.witness 0x80808180818182), (.witness 0x7a7f8581898fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7f8581898ea6), (.witness 0x80808180818182)⟩),
  (38076486664, ⟨(.witness 0x80808180818182), (.witness 0x7b7f8581898ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7f8581898ea6), (.witness 0x80808180818182)⟩),
  (38076519432, ⟨(.witness 0x80808180818182), (.witness 0x7a7f8581898ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7f8581898ea6), (.witness 0x80808180818182)⟩),
  (46666486792, ⟨(.witness 0x7a7f8581878ea5), (.witness 0x7a7f8581888fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7a7f8581888fa6), (.witness 0x80808180818182)⟩),
  (38076425224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076490760, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076523528, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666490888, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (39150191624, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x7f7d8581888fa6) (.branch .bc 1 1 (.witness 0x7f7d8581878fa7) (.witness 0x7e7d85808490aa))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x807d8582878fa8) (.witness 0x7e7d8580848fab)) (.witness 0x7d7d8580838eac))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x84827b81888fa6) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x84827b818790a6) (.branch .ab 1 4 (.branch .bd 2 1 (.witness 0x84837b818590a8) (.branch .bc 2 1 (.witness 0x84827b818590a9) (.witness 0x83837b808390a9))) (.witness 0x84837b80858fa7))) (.witness 0x7d7d8580848fa8))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x85827b81878ea7) (.branch .bd 2 1 (.witness 0x84837b80858ea8) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x84837b81848faa) (.witness 0x7d7d8580838eaa)) (.witness 0x84837b81858ea9)))) (.witness 0x7d7d8580838dab))), (.witness 0x807c8482868ea7), (.witness 0x80808180818182), (.witness 0x85827c81878ea7), (.witness 0x80808180818182)⟩),
  (39150224392, ⟨(.witness 0x80808180818182), (.witness 0x84827b81878ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827c81878da6), (.witness 0x80808180818182)⟩),
  (47740093448, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x81837a81898ea3)) (.witness 0x81837a82878ea6)) (.witness 0x80837b82868da7)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827a81898ea3)) (.witness 0x84827a82878ea6)) (.witness 0x84827b82868da7)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x80847b81898fa5)) (.witness 0x80847c81888ea5)) (.witness 0x80837b81878ea7)), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x85827b81898fa5)) (.witness 0x86827c81888ea5)) (.witness 0x85827b81878ea7)), (.witness 0x80808180818182)⟩),
  (47740158984, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827a81888ea5)) (.witness 0x80808180818182)) (.witness 0x84827a81888da6)) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x85827b81898ea5)) (.witness 0x85827b81888da5)) (.witness 0x85827c81878da7)) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (47740191752, ⟨(.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827a81898ea5)) (.witness 0x80808180818182)) (.witness 0x84827a81898ea6)) (.witness 0x85827b82898da7)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x85827b81898fa5)) (.witness 0x80808180818182)) (.witness 0x86827c81888da6)) (.witness 0x85827b82878da7)), (.witness 0x80808180818182)⟩),
  (47740224520, ⟨(.branch .ac 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81888fa5)) (.witness 0x84827b81888fa5)) (.witness 0x84827b81888fa5)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81888fa5)) (.witness 0x84827b81888fa6)) (.witness 0x85827b81878ea6))), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81888fa4)) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81868fa7))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81868ea6)) (.witness 0x85827b81868ea7))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x85827b81888fa6)) (.witness 0x85827c81878ea7)) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (39150228488, ⟨(.witness 0x80808180818182), (.witness 0x7c7e8582878ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8482868da7), (.witness 0x80808180818182)⟩),
  (39150261256, ⟨(.witness 0x80808180818182), (.witness 0x7b7e8582898da7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7e8482878ea7), (.witness 0x80808180818182)⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (47740130312, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d8581898fa6)) (.witness 0x807d8582898ea5)) (.witness 0x807d8582878ea6)) (.witness 0x807d8582868ca7)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7b7e8581898fa6)) (.witness 0x7b7e8582898ea5)) (.witness 0x7c7e8582878ea6)) (.witness 0x7b7e8582878da7)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d8581898fa6)) (.witness 0x807c8482898ea5)) (.witness 0x817c8482888da6)) (.witness 0x807d8482878da7)), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7b7e8581898fa6)) (.witness 0x7b7e8482898ea5)) (.witness 0x7a7f8482888da6)) (.witness 0x7b7e8482878da7)), (.witness 0x80808180818182)⟩),
  (47740228616, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8581888fa5)) (.witness 0x7c7e8581888fa5)) (.witness 0x7c7e8581878fa6)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8581878ea5)) (.witness 0x7c7e8581878ea5)) (.witness 0x7b7e8482868da6))), (.branch .ad 1 1 (.branch .bc 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8581898fa4)) (.witness 0x80808180818182)) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8581868fa6))) (.witness 0x7b7e8482878da8)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7b7e8481888ea4)) (.witness 0x80808180818182)) (.witness 0x7a7e8482878da6)) (.witness 0x7b7e8582868ea7)), (.witness 0x80808180818182)⟩),
  (39150265352, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740167176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740199944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740232712, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740204040, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740236808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (38076487176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666487304, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076425736, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076491272, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076524040, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666491400, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150224904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (47740093960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)))⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (47740159496, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182)))⟩),
  (47740192264, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)))⟩),
  (47740225032, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .bc 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b))), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))⟩),
  (39150229000, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740130824, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740229128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150265864, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740167688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (47740200456, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740233224, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740204552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740237320, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150225416, ⟨(.witness 0x8681857f878ea4), (.witness 0x8581857e878ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740094472, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740160008, ⟨(.witness 0x8681857f888fa6), (.witness 0x8582847e8a8fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (47740192776, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (47740225544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39150229512, ⟨(.witness 0x85818582878ea4), (.witness 0x84828582878da4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740098568, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740131336, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740196872, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740229640, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150266376, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740102664, ⟨(.witness 0x8083857e8a8ea6), (.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8084857f898ea5)) (.witness 0x8084847f888da5))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (47740168200, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740200968, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740233736, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740106760, ⟨(.witness 0x8080818088889b), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 (.witness 0x8080818088889b) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .bd 2 1 (.witness 0x8080818088889b) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))))⟩),
  (47740172296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740205064, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47740237832, ⟨.order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813869064, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x8080818088889b)⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (48813967368, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x8080818088889b)⟩),
  (48813905928, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x85828481898fa5))) (.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x85828481898fa5)) (.witness 0x85828482888fa6))), (.witness 0x85828482898fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813938696, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813971464, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813975560, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813979656, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18732417032, ⟨.order, .order, .order, (.witness 0x7b82857e898da6), .order, .order⟩),
  (28396097544, ⟨.order, .order, (.branch .ac 1 1 (.witness 0x7b82857f868ea8) (.witness 0x7c8385808690a9)), (.witness 0x7b838380868faa), .order, .order⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (18732417544, ⟨.order, .order, (.witness 0x7a818482898fa4), (.witness 0x7a818482888ea5), .order, .order⟩),
  (28396098056, ⟨(.witness 0x7a818482888fa2), .order, (.witness 0x7a818482888fa4), (.witness 0x80808180818182), .order, .order⟩),
  (18732418056, ⟨(.branch .bc 1 1 (.witness 0x7b7e8581878fa4) (.witness 0x85827b81878fa4)), .order, (.witness 0x7a7e8481878fa6), (.witness 0x80808180818182), .order, .order⟩),
  (28396098568, ⟨(.witness 0x7a7f8581888fa6), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28396099080, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35912321032, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (36986066952, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38059808776, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (35926843400, ⟨(.branch .bd 1 1 (.branch .ad 1 1 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x7b828581878fa6) (.branch .bc 1 4 (.branch .ac 1 2 (.branch .cd 2 1 (.witness 0x7c8285818490a8) (.witness 0x7d838580838fa8)) (.witness 0x7c838581858fa7)) (.witness 0x7c8385808590a5))) (.witness 0x7d8385808490a7)) (.witness 0x7d838680838ea8)) (.witness 0x7d838680858eac)), (.branch .bd 1 1 (.branch .ad 1 1 (.branch .cd 1 1 (.witness 0x7b828581888fa5) (.witness 0x7c82857f878fa4)) (.witness 0x7c82857f868ea5)) (.witness 0x7c82867e868ea6)), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .cd 1 1 (.witness 0x7b828581868ea7) (.branch .bc 1 2 (.branch .ac 1 2 (.branch .cd 2 1 (.witness 0x7c838581838ea9) (.witness 0x7d838680828fab)) (.witness 0x7c838581838da7)) (.witness 0x7b828581848da8))) (.witness 0x7d838580838eab)) (.witness 0x7d838580828ca9)), (.witness 0x7b828482878da7), (.branch .ad 1 1 (.branch .cd 1 1 (.witness 0x7b828481878ea4) (.witness 0x7b82847f878ea4)) (.witness 0x7b82857f878ea7)), (.witness 0x7a828481878ea6)⟩),
  (35926876168, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7c828682868da6) (.branch .bd 1 1 (.witness 0x7c828582868ea5) (.witness 0x7d838680838faa))) (.witness 0x7d838680848dab)), (.branch .ac 1 1 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x7c828581878fa4) (.witness 0x7d838580848fa7)) (.branch .bc 1 1 (.witness 0x7b82857f878fa6) (.branch .bd 2 1 (.witness 0x7c838580858fa4) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c82857f8590a9) (.witness 0x7d838580838fa9)) (.witness 0x7c83857f858fa8))))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x7c828581868ea5) (.witness 0x7d838580838ea8)) (.witness 0x7d838580838ca9))), (.witness 0x7b828582868da7), (.witness 0x7b828582868da7), (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x7b828481878ea4) (.witness 0x7b82847f878fa6)) (.witness 0x7b828481878ea7)), (.witness 0x7b828482878ea6)⟩),
  (35926908936, ⟨(.witness 0x7c828681878da5), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7c828581878ea4) (.witness 0x7c82857f888fa5)) (.witness 0x7c82867f878da4)) (.witness 0x7c82867f878ea6)) (.witness 0x7c828581878da6)), (.witness 0x7b828582868da7), (.witness 0x7b828582868da7), (.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7b828581878ea4) (.witness 0x7b82857f888ea4)) (.witness 0x7b82857f878da5)) (.witness 0x7b828581868ca5)), (.witness 0x7b828482878da6)⟩),
  (35926941704, ⟨(.witness 0x7b828582898da5), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7c828581888ea4) (.witness 0x7c82857f888fa5)) (.witness 0x7c82857f888da4)) (.witness 0x7c82857e898ea7)) (.witness 0x7b828582898da7)), (.witness 0x7b828582898da7), (.witness 0x7b828582878da7), (.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7b828581888ea4) (.witness 0x7b82857f888ea4)) (.witness 0x7b82857f878da5)) (.witness 0x7b828581878da6)), (.witness 0x7b828482878da6)⟩),
  (44516909064, ⟨(.branch .bd 1 1 (.witness 0x7c828581868fa5) (.branch .bc 1 1 (.witness 0x7c828581878fa3) (.witness 0x7c82857f878fa4))), (.branch .bd 1 1 (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x7c828581878fa5) (.witness 0x7c82857f878fa6)) (.witness 0x7b828581878ea5)) (.witness 0x7c82857f868fa6)), (.witness 0x7b828482868da6), (.witness 0x7b828482868da7), (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x7b828581878ea4) (.witness 0x7b82857f868ea5)) (.witness 0x7b828581868ea6)), (.witness 0x7b828482878da6)⟩),
  (35926913032, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (44516913160, ⟨(.branch .bd 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x8080818088889b)), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x8080818088889b)⟩),
  (35926917128, ⟨(.branch .ad 1 1 .order (.branch .bc 1 1 (.witness 0x857f8581878fa5) (.witness 0x867f857f878ea4))), (.witness 0x857f867f878da4), (.witness 0x857e8482868da5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (44516786184, ⟨.order, .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x8080818088889b) .order)⟩),
  (44516818952, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x8080818088889b)⟩),
  (44516851720, ⟨(.branch .ad 1 1 .order (.branch .bc 1 1 (.witness 0x867f8481888ea4) (.witness 0x867f847f888ea4))), (.witness 0x857e847f8a8fa6), (.witness 0x857e8482898fa5), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (44516884488, ⟨(.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (44516917256, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x8080818088889b)⟩),
  (37000589320, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37000654856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37000687624, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (45590654984, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37000593416, ⟨.order, .order, (.witness 0x80847c82878fa6), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37000626184, ⟨.order, .order, (.witness 0x7f7c8481888ea5), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37000658952, ⟨(.witness 0x847e857f898fa6), (.witness 0x847e857e898ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000691720, ⟨(.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (37000622600, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000655368, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590655496, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (37000626696, ⟨(.witness 0x807d8482888fa3), (.witness 0x80808180818182), (.witness 0x7f7c8481888ea3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000659464, ⟨(.witness 0x847e8581898fa6), (.witness 0x847e8582898ea6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590528520, ⟨.order, .order, (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ac 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x80847b81898fa5)) (.witness 0x80808180818182)) (.witness 0x80847c81888da6)) (.witness 0x80847c81888da7)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590561288, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818a8fa5)) (.witness 0x807d85828a8fa5)) (.witness 0x817d8582898fa4)) (.witness 0x817d8482898fa3)) (.witness 0x817d8482888fa2)), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d8581898fa5)) (.witness 0x817c8482898fa5)) (.witness 0x817c8482888ea6)) (.witness 0x817c8482888ea4)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590594056, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8481888fa4))) (.witness 0x857e8481888fa6)), (.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8481898fa5)) (.witness 0x857e8482898fa6)) (.witness 0x857e8482898fa5)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8481898fa5)) (.witness 0x857e8482888fa5)) (.witness 0x857e8482888fa6))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590626824, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590659592, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38074401288, ⟨(.witness 0x847e8581898fa6), (.witness 0x847e8582878da4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (46664270344, ⟨.order, .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664303112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664335880, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8481888fa5))) (.witness 0x847e8581898fa6)), (.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8482898fa4))) (.witness 0x857e8482898fa5)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8482888ea5)) (.witness 0x857e8482888fa6))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664368648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664401416, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38074336264, ⟨(.witness 0x81837b81868fa5), (.witness 0x81837b81878fa6), (.witness 0x8080818088889b), (.witness 0x8080818088889b), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38074369032, ⟨(.witness 0x807c8482878fa4), (.witness 0x7f7d8582878fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38074401800, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (38074434568, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18730319880, ⟨.order, .order, .order, (.witness 0x7b828482878da7), (.branch .ad 1 1 (.branch .cd 1 1 (.witness 0x7b828481878ea4) (.witness 0x7b82857f878ea4)) (.witness 0x7b82847e868da5)), (.witness 0x7a828482878ea6)⟩),
  (18730323976, ⟨.order, .order, (.witness 0x7b818482888fa3), (.witness 0x7a828482888ea4), (.branch .ac 1 1 (.branch .cd 1 1 (.witness 0x7b828481878ea4) (.witness 0x7b82857f878ea6)) (.witness 0x7b828482878da5)), (.witness 0x7a828482878ea5)⟩),
  (27320262664, ⟨(.branch .bd 1 1 (.witness 0x7b828581878fa4) (.branch .bc 1 1 (.witness 0x7b828581888fa3) (.witness 0x7b82857f878fa4))), (.witness 0x7b82857f868fa4), (.witness 0x7a828482878fa6), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.witness 0x8080818088889b)⟩),
  (19804065800, ⟨(.witness 0x7b7e85828a8fa7), (.branch .bd 1 1 (.witness 0x7b81857f888da6) .order), (.witness 0x7a7f8482878ea7), (.witness 0x80808180818182), (.witness 0x7a82847f878da6), (.witness 0x80808180818182)⟩),
  (28394000392, ⟨(.witness 0x7b7e85828a8fa7), (.branch .bd 1 1 (.witness 0x7c8285808690a8) .order), (.witness 0x7a7f8481898fa6), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x8080818088889b) (.witness 0x8080818088889b)), (.witness 0x8080818088889b)⟩),
  (28394000904, ⟨(.witness 0x7a7f8482888fa3), (.witness 0x80808180818182), (.witness 0x7a7f8481898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28394005000, ⟨(.witness 0x7a818581878fa5), (.witness 0x7a828481878fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (29467746824, ⟨(.witness 0x7a818481888fa6), (.witness 0x7a8184828790a6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18713554952, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (18713559048, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (28377235976, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))))) ++ ((((b72.map Prod.fst) ++ (b80.map Prod.fst)) ++ ((b88.map Prod.fst) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst)))) ++ (((b112.map Prod.fst) ++ (b120.map Prod.fst)) ++ ((b128.map Prod.fst) ++ ((b136.map Prod.fst) ++ (b144.map Prod.fst)))))) ++ (((((b152.map Prod.fst) ++ (b160.map Prod.fst)) ++ ((b168.map Prod.fst) ++ ((b176.map Prod.fst) ++ (b184.map Prod.fst)))) ++ (((b192.map Prod.fst) ++ (b200.map Prod.fst)) ++ ((b208.map Prod.fst) ++ ((b216.map Prod.fst) ++ (b224.map Prod.fst))))) ++ ((((b232.map Prod.fst) ++ (b240.map Prod.fst)) ++ ((b248.map Prod.fst) ++ ((b256.map Prod.fst) ++ (b264.map Prod.fst)))) ++ (((b272.map Prod.fst) ++ (b280.map Prod.fst)) ++ ((b288.map Prod.fst) ++ ((b296.map Prod.fst) ++ (b304.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))))) (merge (merge (merge (batch_sound ok72) (batch_sound ok80)) (merge (batch_sound ok88) (merge (batch_sound ok96) (batch_sound ok104)))) (merge (merge (batch_sound ok112) (batch_sound ok120)) (merge (batch_sound ok128) (merge (batch_sound ok136) (batch_sound ok144)))))) (merge (merge (merge (merge (batch_sound ok152) (batch_sound ok160)) (merge (batch_sound ok168) (merge (batch_sound ok176) (batch_sound ok184)))) (merge (merge (batch_sound ok192) (batch_sound ok200)) (merge (batch_sound ok208) (merge (batch_sound ok216) (batch_sound ok224))))) (merge (merge (merge (batch_sound ok232) (batch_sound ok240)) (merge (batch_sound ok248) (merge (batch_sound ok256) (batch_sound ok264)))) (merge (merge (batch_sound ok272) (batch_sound ok280)) (merge (batch_sound ok288) (merge (batch_sound ok296) (batch_sound ok304)))))))
theorem complete : (Enum.suffixes 1 4233 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4233) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover17
