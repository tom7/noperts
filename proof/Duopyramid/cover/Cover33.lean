module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover33
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (36736073920, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (36736106688, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (47473492160, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47473524928, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (47473557696, ⟨(.witness 0x80808180818182), .order, (.witness 0x808081808888a0), .order, .order, .order⟩),
  (36736078016, ⟨.order, .order, (.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x85808680858fab) (.branch .ac 1 1 (.branch .bc 1 2 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)))), (.witness 0x80808180818182), .order, .order⟩),
  (36736110784, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.branch .ad 1 2 .order (.branch .ac 1 2 .order (.witness 0x80808180818182))) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 .order (.branch .ac 1 2 .order (.witness 0x80808180818182))) (.witness 0x85808680858fab)) (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (47473496256, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (47473529024, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473561792, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x85808680858fab))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736082112, ⟨(.witness 0x7c82867e878ea6), .order, (.witness 0x7c82867f888ea3), (.witness 0x7c82867f888fa3), .order, .order⟩),
  (36736114880, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7c82867f878ea7) (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7c82867f878fa7) (.branch .bc 2 1 (.witness 0x7d82867f848fa8) (.branch .ab 1 4 (.branch .bd 2 1 (.witness 0x7d82867f848fa9) (.witness 0x7d838680828fa9)) (.witness 0x7d82867f848fa8)))) (.witness 0x7e838680838fa8))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7c82857f878fa6) (.branch .ab 1 4 (.branch .bc 4 1 (.witness 0x7c82867f858fa7) (.branch .bd 2 1 (.witness 0x7c82867f8490a8) (.witness 0x7d8386808390a8))) (.witness 0x7d8386808590a5))) (.witness 0x7d8386808490a7)) (.witness 0x7e838680838fa6)) (.witness 0x7e8386808390a7))), .order, (.witness 0x7c82867f888fa4), (.witness 0x7c82867f888fa3), .order, .order⟩),
  (37809823936, ⟨(.witness 0x7c82867e898ea7), .order, (.witness 0x7c82857e898ea7), (.witness 0x7c82867f888fa3), .order, .order⟩),
  (37809856704, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x7c82867f878fa7) (.branch .bc 2 1 (.witness 0x7e82877f858ea7) (.branch .bd 2 1 (.witness 0x7d82867f848fa8) (.witness 0x7d838680838faa)))) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7e838680848fab))) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7e838680848eaa)) (.witness 0x7e838680848fa9))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7c82857f878fa6) (.branch .ab 1 4 (.branch .bd 2 1 (.witness 0x7c82867f8590a8) (.witness 0x7d8386808490a7)) (.witness 0x7d8386808590a5))) (.witness 0x7d8386808490a7)) (.witness 0x7e838680838fa6)) (.witness 0x7e8386808390a8))), .order, (.witness 0x7c82857e8a8ea6), (.witness 0x7c82867f888fa5), .order, .order⟩),
  (37809889472, ⟨(.witness 0x7c82867e8a8ea7), .order, (.witness 0x7c82857e8a8ea6), (.witness 0x7c82857f888fa4), .order, .order⟩),
  (47473565888, ⟨(.witness 0x7c82867f878ea6), .order, (.witness 0x7c82867f878fa3), (.witness 0x7c82867f888fa3), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (47473598656, ⟨(.witness 0x7c82867e898ea7), .order, (.witness 0x7c82867f888fa3), (.witness 0x7c82867f888fa3), .order, .order⟩),
  (37809893568, ⟨(.witness 0x80808180888893), .order, (.branch .bd 1 1 (.witness 0x80808180888893) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (47473569984, ⟨(.witness 0x80808180888892), .order, (.branch .bd 1 1 (.witness 0x80808180888892) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (47473602752, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (36736090304, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736123072, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37809897664, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326024896, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (45326057664, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399766720, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399799488, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399832256, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473508544, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473541312, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473574080, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473606848, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (36736078528, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736111296, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473496768, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473529536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473562304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736082624, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x7c828681878fa7) (.branch .bd 1 1 (.witness 0x7c8285828790a8) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7d828681848fa9) (.branch .bd 2 1 (.witness 0x7c8286818490a9) (.witness 0x7d8386808290ab))) (.witness 0x7c8286818390a8)))) (.witness 0x7c828681878fa7)), .order, (.witness 0x7c828681878fa6), (.witness 0x7c818681888fa5), .order, .order⟩),
  (36736115392, ⟨(.witness 0x7c818682878ea6), .order, (.witness 0x7c818681878ea5), (.witness 0x7c818681888fa5), .order, .order⟩),
  (37809824448, ⟨(.branch .ab 1 1 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x7c828582878fa7) (.branch .bc 2 1 (.witness 0x7d828781848ea7) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x7c828681838fa9) (.witness 0x7d8386808290ac)) (.witness 0x7c8286818490a8)))) (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7d838680848fab))) (.witness 0x7b8285828a8ea7)), .order, (.witness 0x7c8286828a8ea7), (.witness 0x7c818681888fa5), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (37809857216, ⟨(.witness 0x7c828682898ea7), .order, (.witness 0x7c8285828a8ea7), (.witness 0x7c818681888ea5), .order, .order⟩),
  (37809889984, ⟨(.witness 0x7c828682898ea7), .order, (.witness 0x7c8285828a8ea7), (.witness 0x7c818681888ea5), .order, .order⟩),
  (47473566400, ⟨(.witness 0x7c828682878ea7), .order, (.witness 0x7b818582878fa7), (.witness 0x7b818681878fa6), .order, .order⟩),
  (47473599168, ⟨(.witness 0x7c828682898ea7), .order, (.witness 0x7c818682878fa6), (.witness 0x7c818681878ea5), .order, .order⟩),
  (37809894080, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473570496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473603264, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736090816, ⟨.order, .order, (.witness 0x847e8582898fa5), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (36736123584, ⟨(.witness 0x847e8582898fa3), .order, (.witness 0x847e8682898fa2), (.witness 0x80808180818182), .order, .order⟩),
  (37809898176, ⟨(.witness 0x847e8582888fa4), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45326025408, ⟨.order, .order, (.witness 0x847e8582898fa5), (.witness 0x80808180818182), .order, .order⟩),
  (45326058176, ⟨(.witness 0x847e85828990a3), .order, (.witness 0x847e85828990a4), (.witness 0x80808180818182), .order, .order⟩),
  (46399767232, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399800000, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399832768, ⟨(.witness 0x847e85828890a2), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473509056, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (47473541824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473574592, ⟨(.witness 0x847e8582898fa4), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473607360, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736083136, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736115904, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809824960, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809857728, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809890496, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (47473501376, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473534144, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473566912, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473599680, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809829056, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809861824, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809894592, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473505472, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47473538240, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473571008, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473603776, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736091328, ⟨(.witness 0x80837b818890a3), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736124096, ⟨(.witness 0x807d85818790a1), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809833152, ⟨(.witness 0x7f837b818990a5), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809865920, ⟨(.witness 0x817d85818990a4), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809898688, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (45326025920, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80837b818890a3))) (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45326058688, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a2)) (.witness 0x807d85818890a3))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a5)) (.witness 0x807d85818990a4)) (.witness 0x807d85818990a2)) (.witness 0x817d85818890a3))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399767744, ⟨(.branch .ab 1 1 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80837b818990a3)) (.witness 0x80837b818890a2)) (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399800512, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a4)) (.witness 0x817d85818890a4)) (.witness 0x817d85818890a3)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a4)) (.witness 0x807d85818990a3)) (.witness 0x807d85818890a3)) (.witness 0x817d85818890a3))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473575104, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473607872, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736087744, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736120512, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (37809895104, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473505984, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473538752, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473604288, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37809899200, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45326026432, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45326059200, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46399768256, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (46399801024, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473575616, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473608384, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736092352, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36736125120, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37809899712, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326026944, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326059712, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (46399768768, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399801536, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46399834304, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473510592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473543360, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473576128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473608896, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47473514688, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (47473547456, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473580224, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47473612992, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36733976768, ⟨(.witness 0x847f7b82878da2), (.witness 0x857f7b82888ea0), (.witness 0x7c82857e868ea4), .order, .order, .order⟩),
  (36734009536, ⟨.order, .order, (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x7e8386808390a8)) (.branch .bd 2 1 .order (.branch .ab 1 1 (.witness 0x7e8386808490ab) (.branch .ac 1 1 (.branch .bc 1 2 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))))), (.branch .ad 1 1 (.witness 0x7c82867f898fa4) (.witness 0x80808180818182)), .order, .order⟩),
  (36734042304, ⟨(.witness 0x7c82867e888ea6), (.witness 0x847f7a82878da3), (.witness 0x7c82867f888ea5), (.witness 0x7c82867f888fa3), .order, .order⟩),
  (45324042432, ⟨(.witness 0x857f7b82868ea1), (.witness 0x857f7b82898ea2), (.witness 0x7c82867f868ea1), (.witness 0x7c82857f898fa3), .order, .order⟩),
  (36733980864, ⟨(.branch .ac 1 1 (.witness 0x847f7b82898ea6) .order), .order, (.branch .ac 1 1 (.witness 0x7c81857e878ea7) .order), .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (36734013632, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .bc 1 1 (.branch .ac 1 2 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x7e8386808490a9)) (.branch .ac 1 1 (.witness 0x7e8386808490aa) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x7c82857f898fa5) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (36734046400, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x7c82867e888ea7) (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7c82867e888ea8) (.witness 0x85808680848eab)) (.witness 0x85808680848eaa))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x7c82867f888ea7) (.witness 0x85808680848fac)) (.witness 0x85808680848fab)) (.witness 0x85808680848faa)) (.witness 0x85808680848fa9))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x85808680858fab))), (.witness 0x7c82867f898ea4), (.witness 0x7c82867f898fa4), (.branch .bd 1 1 (.branch .ad 1 1 .order (.witness 0x80808180888894)) (.witness 0x80808180818182)), (.witness 0x7c82867f898fa4)⟩),
  (45324046528, ⟨(.branch .ad 1 1 (.witness 0x7c82867e898da7) .order), .order, (.branch .ad 1 1 (.witness 0x7c82867f878fa4) .order), (.branch .ad 1 1 (.witness 0x7c82867f888fa3) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37807784128, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46397784256, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .bd 1 1 (.witness 0x80808180818182) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (37807788224, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680848eab))) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x85808680848fab)) (.witness 0x85808680858fab))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680848fab)) (.witness 0x85808680848fab)) (.witness 0x85808680848fab)) (.witness 0x85808680848faa))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x85808680858fab))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46397788352, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180888892) .order) .order), .order, (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180888891) .order) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37807792320, ⟨(.witness 0x80808180818182), (.witness 0x7c82867f878fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c82867f888fa3), (.witness 0x80808180818182)⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (37807825088, ⟨(.witness 0x80808180818182), (.witness 0x7c82857e898ea7), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x7c82867f888fa3), (.witness 0x80808180818182)⟩),
  (38881525952, ⟨(.witness 0x7c817b82878ea6), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47471395008, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47471427776, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471460544, ⟨(.witness 0x7b827b828a8fa4), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47471526080, ⟨.order, (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (38881530048, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x858086808390a9))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x85808680858fab))), (.branch .ad 1 1 .order (.witness 0x857f867f898fa4)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471431872, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (47471464640, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x858086808390a9))), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x85808680858fab))), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471530176, ⟨.order, .order, .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (38881566912, ⟨(.witness 0x80808180818182), (.witness 0x7c82857e8a8ea7), (.witness 0x80808180888893), (.witness 0x80808180888893), (.witness 0x7c82867f888ea3), (.witness 0x80808180818182)⟩),
  (47471468736, ⟨(.witness 0x7b827b828a8fa5), (.witness 0x7b82857e8a8fa5), (.witness 0x7b827b828a8fa5), (.witness 0x80808180818182), (.witness 0x7b82857e8a8fa5), (.witness 0x80808180818182)⟩),
  (47471501504, ⟨(.witness 0x80808180818182), (.witness 0x7b82857e8a8fa5), (.witness 0x83807b838a90a3), (.witness 0x857f7b838892a0), (.witness 0x7c82857f898fa3), (.witness 0x80808180818182)⟩),
  (47471534272, ⟨.order, (.witness 0x7b82857e8a8fa4), .order, .order, (.witness 0x7b82857e898fa5), (.witness 0x80808180818182)⟩),
  (47471505600, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471538368, ⟨.order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (36733977280, ⟨.order, .order, (.branch .ad 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x7b8186828690a5) (.branch .ac 1 2 (.branch .bc 1 2 (.branch .cd 2 1 (.witness 0x7c8286818490a8) (.witness 0x7d8386808390ab)) (.witness 0x7c8286818490a7)) (.witness 0x7c818681858fa6))) (.witness 0x7b8186818790a5)) (.branch .ab 1 1 (.witness 0x7d838680858fab) (.branch .ac 1 1 (.branch .bc 1 2 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)))), (.witness 0x7b818681888fa4), .order, (.witness 0x7b818681898fa4)⟩),
  (36734010048, ⟨(.witness 0x7c818682898ea4), (.branch .ac 1 1 .order (.witness 0x7b818582898fa5)), (.witness 0x7c818682888ea4), (.witness 0x7c818681888ea4), (.witness 0x7b8285828a8fa6), (.witness 0x7b818682898fa4)⟩),
  (36734042816, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x7c828682898ea8) (.branch .bd 1 1 (.witness 0x7c818682898ea8) (.witness 0x85808680838fab))) (.witness 0x7c818682898ea7)), (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x7c818682898ea7) (.witness 0x85808680858fab)) (.witness 0x7c818582898ea6))), (.witness 0x7c818681888ea6), (.witness 0x7c818681888ea5), (.witness 0x7b8185828a8ea7), (.witness 0x7b818681898fa5)⟩),
  (45324042944, ⟨(.witness 0x7b8185828a8fa5), .order, (.witness 0x7b818682878fa4), (.witness 0x7c818681888fa4), (.witness 0x7b8285828a8fa6), (.witness 0x7b818681898fa4)⟩),
  (36733981376, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7b8185828690a5) (.branch .ac 1 4 .order (.witness 0x7c8285818590a7))) (.branch .ac 1 2 (.branch .cd 4 1 (.witness 0x80808180818182) .order) (.witness 0x80808180818182))) (.branch .bc 1 1 (.branch .ac 1 2 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))) (.witness 0x7b8185828790a0)), (.witness 0x7b8185828890a2), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x7b8185828690a5) (.branch .ac 1 4 (.branch .bc 1 2 (.branch .cd 2 1 (.witness 0x7c8286818390a8) (.witness 0x7d8286808390ab)) (.witness 0x7c8286818490a7)) (.witness 0x7b8286818590a6))) (.witness 0x7d8386808590ab)) (.witness 0x7b8185828790a5)) (.witness 0x7b8185818790a3)), (.witness 0x7b8186818890a4), (.witness 0x7b8185828890a3), (.witness 0x7b8185818890a3)⟩),
  (36734014144, ⟨(.witness 0x7c818682888ea1), (.witness 0x7c818682878ea0), (.witness 0x7c818682888ea3), (.witness 0x7c818681888ea3), (.witness 0x7b818582888fa0), (.witness 0x7b818681888fa3)⟩),
  (36734046912, ⟨(.witness 0x7c818682878ea5), (.witness 0x7c818682878fa3), (.witness 0x7c818681888ea5), (.witness 0x7c818681888fa4), (.witness 0x7b818582888fa1), (.witness 0x7b818681888fa2)⟩),
  (45324047040, ⟨(.witness 0x7b818582878fa2), (.witness 0x7b8185828890a1), (.witness 0x7b818681878fa3), (.witness 0x7b818681878fa3), (.witness 0x7b818582878fa0), (.witness 0x7b818681888fa3)⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (37807784640, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680848fab))) (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x85808680858fab)) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397784768, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807788736, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397788864, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807792832, ⟨(.witness 0x80808180818182), (.witness 0x7c828681878fa6), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b818681878fa5), (.witness 0x80808180818182)⟩),
  (37807825600, ⟨(.witness 0x80808180818182), (.witness 0x7c828582898ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b818681888fa4), (.witness 0x80808180818182)⟩),
  (38881526464, ⟨(.branch .ad 1 1 .order (.branch .ab 1 1 (.branch .bd 2 1 (.witness 0x847e86828690a4) (.branch .bc 1 1 (.witness 0x857e85828690a7) (.branch .ab 1 2 (.branch .bd 4 1 (.witness 0x857f86818490a8) (.branch .bc 2 1 (.witness 0x857f86818390a9) (.witness 0x868086808290ac))) (.witness 0x857f86818490a7)))) (.witness 0x847e86818790a5))), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x85808680858fab))), (.witness 0x847e8682888fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471395520, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (47471428288, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471461056, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x857e8581898fa6) (.branch .bd 1 1 (.witness 0x857e8581898fa6) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x857f8581858fa8) (.branch .bd 2 1 (.witness 0x857f8581858fa8) (.witness 0x868086808390ac))) (.witness 0x847e8582858fa6)))) (.witness 0x857e85828990a5)), (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.branch .bc 2 1 (.witness 0x80808180818182) (.branch .ab 1 2 (.branch .bd 2 1 (.witness 0x8080818088889d) (.witness 0x858086808390ab)) (.witness 0x80808180818182)))) (.witness 0x80808180818182))), (.witness 0x857e85828a90a5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471526592, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881530560, ⟨(.witness 0x847e8682888ea5), (.witness 0x80808180818182), (.witness 0x847e8682888fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471432384, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471465152, ⟨(.witness 0x847e85828a8fa5), (.witness 0x80808180818182), (.witness 0x857e85828a8fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471530688, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881567424, ⟨(.witness 0x80808180818182), (.witness 0x7b8285828a8ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c818682888fa4), (.witness 0x80808180818182)⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (47471469248, ⟨(.witness 0x857e85828a8fa5), (.witness 0x7b8185828a8fa5), (.witness 0x857e85828a8fa5), (.witness 0x80808180818182), (.witness 0x7b8185828a8fa5), (.witness 0x80808180818182)⟩),
  (47471502016, ⟨(.witness 0x80808180818182), (.witness 0x7b8185828a8fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b8185828a8fa5), (.witness 0x80808180818182)⟩),
  (47471534784, ⟨(.witness 0x7b818582898fa5), (.witness 0x7b818582898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b818582898fa5), (.witness 0x80808180818182)⟩),
  (47471506112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471538880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36733977792, ⟨(.witness 0x80808180818182), (.witness 0x85827b81878fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b818890a2), (.witness 0x80808180818182)⟩),
  (36734010560, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680838faa)) (.witness 0x7d7e8680838fa9)), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x85827a81878fa3) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x85827b818790a6) (.witness 0x7c7d86808490a8)) (.witness 0x7d7d86808490a7))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680838fa8)) (.witness 0x7e7d8680838fa4))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81888fa2), (.witness 0x80808180818182)⟩),
  (36734043328, ⟨(.witness 0x80808180818182), (.witness 0x84827a81878ea4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x84827a81888fa2), (.witness 0x80808180818182)⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (45324043456, ⟨(.witness 0x85827b81878fa3), (.witness 0x85817b81888fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827a81878fa2), (.witness 0x80808180818182)⟩),
  (36733981888, ⟨(.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838fa9)) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838fa9)) (.witness 0x7d7e8680838fa9))), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x7b7f8681878fa2) (.branch .ab 1 2 (.branch .bc 1 1 (.witness 0x7b7e86818690a5) (.branch .bd 2 1 (.witness 0x7c7e8680848fa5) (.branch .ab 1 4 (.branch .bc 2 1 (.witness 0x7c7e86818490a9) (.witness 0x7d7d86808290ab)) (.witness 0x7c7e86818490a7)))) (.witness 0x7b7e85818790a4))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x7b7e85818790a5) (.branch .bd 2 1 (.witness 0x7c7e86818490a4) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c7e86818490a8) (.witness 0x7d7d86808290ab)) (.witness 0x7c7e86818490a6)))) (.witness 0x7b7f85818790a5))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f85818790a3), (.witness 0x80808180818182)⟩),
  (36734014656, ⟨(.witness 0x80808180818182), (.witness 0x7c7f8682878ea3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f8681888fa3), (.witness 0x80808180818182)⟩),
  (36734047424, ⟨(.witness 0x80808180818182), (.witness 0x7c7e8681878fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f8681888fa3), (.witness 0x80808180818182)⟩),
  (45324047552, ⟨(.witness 0x7b7f85818790a3), (.witness 0x7b7f85818790a4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f85818790a4), (.witness 0x80808180818182)⟩),
  (37807719616, ⟨(.witness 0x80808180818182), (.witness 0x85817b81898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85817b818990a4), (.witness 0x80808180818182)⟩),
  (37807752384, ⟨(.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680848fab))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838fa9)) (.witness 0x80808180818182))), (.branch .ac 1 1 (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x85817b818990a6) (.branch .bd 1 1 (.witness 0x7b7f867f8990a4) (.branch .ab 1 4 (.branch .bc 2 1 (.witness 0x7c7e86808490a8) (.witness 0x7d7d86808490ab)) (.witness 0x7c7e86808590a5)))) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d86808490a7))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7e8680838fa8)) (.witness 0x7e7d8680838fa7))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85827b81888fa2), (.witness 0x80808180818182)⟩),
  (37807785152, ⟨(.witness 0x80808180818182), (.witness 0x85817a81898fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85817b81898fa4), (.witness 0x80808180818182)⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (37807817920, ⟨(.witness 0x80808180818182), (.witness 0x85827b828a8ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85817b81898fa4), (.witness 0x80808180818182)⟩),
  (46397785280, ⟨(.witness 0x85817b81878fa3), (.witness 0x85817b81888fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x85817b818990a4), (.witness 0x80808180818182)⟩),
  (37807723712, ⟨(.branch .ac 1 1 (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680848fab))) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680848fab))) (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x7d7d8680848fab)) (.witness 0x7d7d8680848fab))), (.branch .ad 1 1 (.branch .bc 1 1 (.witness 0x7b7f85818990a5) (.branch .bd 1 1 (.witness 0x7b7f86818890a5) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c7e8681848fa6) (.witness 0x7d7e86808390ab)) (.witness 0x7b7f8681848fa1)))) (.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x7b7f85818790a5) (.branch .bd 2 1 (.witness 0x7c7e86818590a4) (.branch .ab 1 2 (.branch .bc 2 1 (.witness 0x7c7e86818490a8) (.witness 0x7d7d86808390ab)) (.witness 0x7c7e86818490a6)))) (.witness 0x7b7f85818790a5))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f85818890a4), (.witness 0x80808180818182)⟩),
  (37807756480, ⟨(.witness 0x80808180818182), (.witness 0x7b7f8681898fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f8681888fa4), (.witness 0x80808180818182)⟩),
  (37807789248, ⟨(.witness 0x80808180818182), (.witness 0x7b7f8681898fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f8681878fa2), (.witness 0x80808180818182)⟩),
  (37807822016, ⟨(.witness 0x80808180818182), (.witness 0x7b7f85828a8ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c7f8681888ea2), (.witness 0x80808180818182)⟩),
  (46397789376, ⟨(.witness 0x7b7f85818790a4), (.witness 0x7b7f85818890a4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7b7f85818990a5), (.witness 0x80808180818182)⟩),
  (37807727808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (37807760576, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807793344, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807826112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397793472, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881526976, ⟨(.witness 0x80808180818182), (.witness 0x84827a81888fa4), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x84827b81888fa4), (.witness 0x80808180818182)⟩),
  (38881559744, ⟨(.witness 0x80808180818182), (.witness 0x84827b82898ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x84827b81898fa4), (.witness 0x80808180818182)⟩),
  (47471461568, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827a81888fa5)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81888fa2)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (47471494336, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x84827b81898fa5)) (.witness 0x84827a81898fa4)) (.witness 0x84827b828a8ea7)) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.branch .bc 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x85827b81898fa4)) (.witness 0x84827b81898fa3)) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (38881531072, ⟨(.witness 0x80808180818182), (.witness 0x7c7e8681878fa5), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c7e8681878fa2), (.witness 0x80808180818182)⟩),
  (38881563840, ⟨(.witness 0x80808180818182), (.witness 0x7c7e85828a8ea7), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x7c7e8681888fa2), (.witness 0x80808180818182)⟩),
  (47471465664, ⟨(.witness 0x80808180818182), (.branch .ad 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8581898fa5)) (.witness 0x80808180818182)) (.witness 0x7c7e8681898fa4)) (.witness 0x7c7e8681888ea5)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7b7e85818990a5)) (.witness 0x7b7e85818990a4)) (.witness 0x7c7e85818990a4)) (.witness 0x7b7f8681888fa3)) (.witness 0x7c7f8681888fa4)), (.witness 0x80808180818182)⟩),
  (47471498432, ⟨(.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7c7e8681898fa4)) (.witness 0x7c7e8681898fa4)) (.witness 0x7c7e86828a8ea7)) (.witness 0x7c7e85828a8ea7)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x7b7e85818990a5)) (.witness 0x7b7e85818990a4)) (.witness 0x7c7e8581898fa4)) (.witness 0x7b7e8581888fa5)) (.witness 0x7c7f8681888fa5)), (.witness 0x80808180818182)⟩),
  (38881567936, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471469760, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471502528, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471535296, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (47471506624, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471539392, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807785664, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397785792, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (37807789760, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397789888, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807728320, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807761088, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (37807793856, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37807826624, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46397793984, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471462080, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471494848, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (47471466176, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471498944, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881568448, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (47471470272, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471503040, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471535808, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471507136, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471539904, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881528000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471397056, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471429824, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (47471462592, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471528128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38881532096, ⟨(.witness 0x85818682878fa0), (.witness 0x84828682888fa3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471401152, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471433920, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471466688, ⟨(.witness 0x85818582888fa0), (.witness 0x85828582898fa3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471532224, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38881568960, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (47471405248, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471438016, ⟨(.witness 0x808385828a8fa5), (.branch .ac 1 1 (.branch .ad 1 2 .order (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x808385828990a5)) (.witness 0x808385828990a4))) (.witness 0x808385828a8fa5)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471470784, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471503552, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471536320, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471409344, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471442112, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471474880, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (47471507648, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47471540416, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545204416, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48545237184, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (48545269952, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545208512, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 (.branch .cd 2 1 (.witness 0x858285818990a4) (.branch .ac 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.witness 0x858285818990a5)) (.witness 0x858285818990a4))) (.witness 0x858285818990a4))), (.witness 0x858285828990a3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545241280, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545274048, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (48545278144, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48545282240, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28127396032, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127400128, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127396544, ⟨.order, .order, (.witness 0x7b818682888fa3), (.witness 0x80808180818182), .order, .order⟩),
  (28127400640, ⟨(.witness 0x7b8185828890a1), .order, (.witness 0x7b8185818890a2), (.witness 0x80808180818182), .order, .order⟩),
  (28127397056, ⟨(.witness 0x85817b818890a3), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28127401152, ⟨(.witness 0x7b7f85818890a3), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (28127397568, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28127401664, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36717365440, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36717369536, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37791107264, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37791111360, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36731990208, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (45321957568, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (36731896000, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36731928768, ⟨.order, .order, (.witness 0x807d8682888fa3), (.witness 0x80808180818182), .order, .order⟩),
  (36731961536, ⟨(.witness 0x857e857f888fa3), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36731994304, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45321830592, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (45321863360, ⟨.order, .order, (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a5)) (.witness 0x807d85818990a4)) (.witness 0x807d85828990a4)) (.witness 0x807d85828890a5)) (.witness 0x817d8582898fa4)), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (45321896128, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e857f888fa3))) (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (45321928896, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (45321961664, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (36731990720, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45321958080, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36731896512, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36731929280, ⟨(.witness 0x807d85828890a1), (.witness 0x80808180818182), (.witness 0x807d85828890a2), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36731962048, ⟨(.witness 0x847e8581888fa3), (.witness 0x847e8682888fa3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36731994816, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45321831104, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (45321863872, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 .order (.witness 0x807d85828990a2)) (.witness 0x817d85828890a4)) (.witness 0x817d85828890a3)), (.witness 0x80808180818182), (.branch .ad 1 1 (.branch .bd 1 1 (.branch .ad 1 2 (.branch .bd 1 2 (.branch .cd 1 1 (.witness 0x80808180818182) (.witness 0x807d85818990a5)) (.witness 0x807d85818990a4)) (.witness 0x807d85828990a4)) (.witness 0x807d85818890a4)) (.witness 0x817d85818890a3)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45321896640, ⟨(.branch .ac 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e85818990a4)) (.witness 0x857e85818890a3))) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8581898fa3)) (.witness 0x857e85818990a4)) (.witness 0x857e85818890a4)) (.witness 0x847e85818890a2))), (.branch .ad 1 1 (.branch .cd 1 1 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8581898fa5)) (.witness 0x857e85818990a4)) (.witness 0x857e85828990a4)) (.witness 0x857e85828990a4)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45321929408, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45321962176, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37805703360, ⟨(.witness 0x847e857f888fa3), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46395572416, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (46395605184, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (46395637952, ⟨(.branch .ab 1 1 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e857f888fa3))) (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (46395670720, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (46395703488, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37805703872, ⟨(.witness 0x847e8581888fa3), (.witness 0x847e8682888fa3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395572928, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395605696, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395638464, ⟨(.branch .ac 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x847e85818990a4))) (.witness 0x847e85818990a4)) (.branch .ad 1 1 (.branch .cd 1 2 (.branch .ad 1 2 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e85818990a4)) (.witness 0x847e85818990a4)) (.witness 0x847e85818990a4)) (.witness 0x847e85818890a3))), (.branch .ad 1 1 (.branch .ad 1 2 (.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x857e8582898fa4))) (.witness 0x857e85828990a4)) (.witness 0x847e85828990a3)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395671232, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46395704000, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (37805704384, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37805737152, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28125298880, ⟨(.branch .bd 1 1 (.witness 0x85817b82888fa1) .order), (.witness 0x808081808888a0), (.witness 0x85827b81888fa2), (.witness 0x80808180818182), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.witness 0x80808180818182)⟩),
  (28125302976, ⟨(.branch .ad 1 1 (.witness 0x7b7e85828a8ea7) .order), (.branch .ac 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) (.witness 0x80808180888896)), (.witness 0x7b7f8681888fa3), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩),
  (28125307072, ⟨(.witness 0x7b82857f8890a3), (.witness 0x7b82857f8790a2), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28125299392, ⟨(.branch .ac 1 1 (.witness 0x85827b81898ea8) (.witness 0x80808180888896)), (.witness 0x80808180888896), (.witness 0x85827a81888fa1), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28125303488, ⟨(.witness 0x7b7f85828890a1), (.witness 0x80808180818182), (.witness 0x7b7f85818890a2), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28125307584, ⟨(.witness 0x7b8185818890a3), (.witness 0x7b8185818790a3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def b312 : Batch := [
  (29199048896, ⟨(.witness 0x7b81857f8890a3), (.witness 0x7b82857f8790a2), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29199049408, ⟨(.witness 0x7b8185818890a3), (.witness 0x7b8185818790a3), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28108538048, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28108538560, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok312 : runBatch b312 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ (b48.map Prod.fst)) ++ ((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))))) ++ ((((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ ((b104.map Prod.fst) ++ (b112.map Prod.fst)))) ++ (((b120.map Prod.fst) ++ (b128.map Prod.fst)) ++ ((b136.map Prod.fst) ++ ((b144.map Prod.fst) ++ (b152.map Prod.fst)))))) ++ (((((b160.map Prod.fst) ++ (b168.map Prod.fst)) ++ ((b176.map Prod.fst) ++ ((b184.map Prod.fst) ++ (b192.map Prod.fst)))) ++ (((b200.map Prod.fst) ++ (b208.map Prod.fst)) ++ ((b216.map Prod.fst) ++ ((b224.map Prod.fst) ++ (b232.map Prod.fst))))) ++ ((((b240.map Prod.fst) ++ (b248.map Prod.fst)) ++ ((b256.map Prod.fst) ++ ((b264.map Prod.fst) ++ (b272.map Prod.fst)))) ++ (((b280.map Prod.fst) ++ (b288.map Prod.fst)) ++ ((b296.map Prod.fst) ++ ((b304.map Prod.fst) ++ (b312.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (batch_sound ok48)) (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))))) (merge (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (merge (batch_sound ok104) (batch_sound ok112)))) (merge (merge (batch_sound ok120) (batch_sound ok128)) (merge (batch_sound ok136) (merge (batch_sound ok144) (batch_sound ok152)))))) (merge (merge (merge (merge (batch_sound ok160) (batch_sound ok168)) (merge (batch_sound ok176) (merge (batch_sound ok184) (batch_sound ok192)))) (merge (merge (batch_sound ok200) (batch_sound ok208)) (merge (batch_sound ok216) (merge (batch_sound ok224) (batch_sound ok232))))) (merge (merge (merge (batch_sound ok240) (batch_sound ok248)) (merge (batch_sound ok256) (merge (batch_sound ok264) (batch_sound ok272)))) (merge (merge (batch_sound ok280) (batch_sound ok288)) (merge (batch_sound ok296) (merge (batch_sound ok304) (batch_sound ok312)))))))
theorem complete : (Enum.suffixes 1 4296 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 4296) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover33
