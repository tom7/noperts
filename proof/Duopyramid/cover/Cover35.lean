module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover35
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (18750898435, ⟨(.witness 0x80808180818182), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (28414607619, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (44520702211, ⟨(.witness 0x80808180818182), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (46668218627, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (18750902531, ⟨.order, .order, (.branch .bd 1 1 .order (.witness 0x8080818088889b)), (.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, .order⟩),
  (28414611715, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 .order (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182))), (.branch .ab 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (37004513539, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004546307, ⟨(.witness 0x80808180818182), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (38078320899, ⟨.order, .order, (.branch .bd 1 1 .order (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.witness 0x80808180818182), .order, .order⟩),
  (44520706307, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (45594480899, ⟨(.witness 0x80808180818182), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (46668222723, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741931779, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741964547, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741997315, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742030083, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (28414619907, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520714499, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46668230915, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004558595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594493187, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741976835, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520722691, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594497283, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (46668239107, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741980931, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18750903043, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28414612227, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004514051, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004546819, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078321411, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520706819, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (45594448643, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594481411, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668223235, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668256003, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741932291, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741965059, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741997827, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742030595, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (18750907139, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28414616323, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35930776323, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004550915, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078292739, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594485507, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741969155, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28414620419, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (37004522243, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004555011, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078329603, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520715011, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594489603, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668231427, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741940483, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741973251, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (47742006019, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742038787, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004526339, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37004559107, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38078333699, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594460931, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594493699, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668268291, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (47741944579, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (47741977347, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742010115, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742042883, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520723203, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594497795, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46668239619, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47741948675, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47741981443, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47742014211, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742046979, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28414621443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520716035, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668232451, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004560131, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45594494723, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (47741978371, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44520724227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594498819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668240643, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741982467, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37004560643, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520720643, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594495235, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (46668237059, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741978883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594499331, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741982979, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44520725251, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45594499843, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668241667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47741983491, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (18748801283, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b))), (.branch .ad 1 1 .order (.witness 0x8080818088889b)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x8080818088889b)))⟩),
  (18748834051, ⟨.order, .order, (.branch .bd 1 1 .order (.witness 0x8080818088889b)), (.branch .bd 1 1 .order (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b)))), .order, .order⟩),
  (27338801411, ⟨.order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))) (.witness 0x8080818088889b)), .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))), .order⟩),
  (44518605059, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x8080818088889b), (.branch .ac 1 1 .order (.witness 0x8080818088889b)), (.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182))⟩),
  (44518637827, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, .order⟩),
  (44518670595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44518703363, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (28412514563, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (37002416387, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37002449155, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37002514691, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182)))⟩),
  (45592350979, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45592383747, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (45592449283, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45592482051, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29486289155, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (46666092803, ⟨(.witness 0x8080818088889b), .order, (.witness 0x8080818088889b), .order, .order, .order⟩),
  (46666125571, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (46666158339, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46666191107, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47739863299, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39149965571, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47739867395, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47739965699, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (47739875587, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (48813605123, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813641987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813674755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813707523, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18748801795, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.witness 0x8080818088889b))))⟩),
  (18748834563, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (27338801923, ⟨(.witness 0x80808180818182), (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) .order), (.witness 0x80808180818182), (.witness 0x80808180818182), (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182)⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (44518605571, ⟨.order, .order, (.witness 0x8080818088889b), (.witness 0x8080818088889b), .order, (.witness 0x8080818088889b)⟩),
  (44518638339, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (44518671107, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (44518703875, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (19822576387, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28412510979, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002412803, ⟨.order, .order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order)⟩),
  (37002445571, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (37002478339, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (37002511107, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592380163, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592478467, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28412515075, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (28412547843, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002416899, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002449667, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (37002482435, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37002515203, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592384259, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592417027, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45592482563, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29486289667, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666093315, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666126083, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (46666158851, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666191619, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076162819, ⟨.order, .order, (.branch .ac 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076195587, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076228355, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38076261123, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666130179, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666228483, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (39149961987, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (47739831043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47739863811, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739896579, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47739929347, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739962115, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (39149966083, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739835139, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (47739867907, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739933443, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739966211, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39150002947, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739904771, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739970307, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739843331, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739876099, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (47739908867, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739941635, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739974403, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813605635, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813703939, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813642499, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813675267, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813708035, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (48813712131, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813716227, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29486290691, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666094339, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46666127107, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666159875, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46666192643, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739864835, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (39149967107, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (47739868931, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739967235, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739877123, ⟨(.witness 0x848286818d978a), (.witness 0x858186818d978a), (.witness 0x838286818e978c), (.witness 0x838286818f978c), (.witness 0x858185818d978a), (.witness 0x858285818f978a)⟩),
  (48813606659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813643523, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813676291, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813709059, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (47739865347, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39149967619, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739836675, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47739869443, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739934979, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739967747, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47739877635, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813644035, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (48813709571, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (48813607683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813644547, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813677315, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48813710083, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18732122371, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (18732187907, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28395868419, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (35912057091, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36985803011, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38059544835, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18732122883, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18732188419, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28395868931, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35912057603, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36985799427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (36985803523, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38059545347, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (38059549443, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (28395869955, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35912058627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36985804547, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38059546371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35912059139, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (36985805059, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38059546883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27336716547, ⟨.order, .order, (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), (.branch .ac 1 1 (.witness 0x80808180818182) (.branch .ab 1 1 (.witness 0x80808180818182) (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)))), .order, .order⟩),
  (44516520195, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (44516552963, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44516585731, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (44516618499, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35926655235, ⟨.order, .order, (.witness 0x7d828581868da5), (.witness 0x7d828582868da9), .order, .order⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (44516589827, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (44516655363, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (44516528387, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516561155, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44516593923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516626691, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44516659459, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28410426115, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (37000327939, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37000360707, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (37000426243, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))⟩),
  (45590262531, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590295299, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590360835, ⟨.order, (.witness 0x85837c80919583), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590393603, ⟨(.witness 0x86808581909588), (.witness 0x867f8581909589), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000332035, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (37000364803, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (37000430339, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590266627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590299395, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590364931, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590397699, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (45590270723, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590303491, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (45590369027, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45590401795, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38074139395, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664073987, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664139523, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664012547, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46664045315, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46664078083, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (46664110851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46664143619, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47737786627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47737787139, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (47737885443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47737788163, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (18730025219, ⟨(.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order)⟩),
  (18730090755, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (18730029315, ⟨(.branch .bc 1 1 (.witness 0x80808180818182) (.branch .bd 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182))), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, (.witness 0x80808180818182)⟩),
  (18730094851, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (27320033539, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35909959939, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35909964035, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (35909972227, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (28393771779, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36983702275, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (36983706371, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (36983714563, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (29467517699, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38057444099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38057448195, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38057456387, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (39131189507, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39131194115, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (39131198211, ⟨.order, .order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (18713260291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18713325827, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18713297155, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18713329923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18713334019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28376974083, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28377006851, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (28377010947, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35893203203, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36966945539, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38040687363, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ ((b56.map Prod.fst) ++ (b64.map Prod.fst))))) ++ ((((b72.map Prod.fst) ++ (b80.map Prod.fst)) ++ ((b88.map Prod.fst) ++ ((b96.map Prod.fst) ++ (b104.map Prod.fst)))) ++ (((b112.map Prod.fst) ++ (b120.map Prod.fst)) ++ ((b128.map Prod.fst) ++ ((b136.map Prod.fst) ++ (b144.map Prod.fst)))))) ++ (((((b152.map Prod.fst) ++ (b160.map Prod.fst)) ++ ((b168.map Prod.fst) ++ ((b176.map Prod.fst) ++ (b184.map Prod.fst)))) ++ (((b192.map Prod.fst) ++ (b200.map Prod.fst)) ++ ((b208.map Prod.fst) ++ ((b216.map Prod.fst) ++ (b224.map Prod.fst))))) ++ ((((b232.map Prod.fst) ++ (b240.map Prod.fst)) ++ ((b248.map Prod.fst) ++ ((b256.map Prod.fst) ++ (b264.map Prod.fst)))) ++ (((b272.map Prod.fst) ++ (b280.map Prod.fst)) ++ ((b288.map Prod.fst) ++ ((b296.map Prod.fst) ++ (b304.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (merge (batch_sound ok56) (batch_sound ok64))))) (merge (merge (merge (batch_sound ok72) (batch_sound ok80)) (merge (batch_sound ok88) (merge (batch_sound ok96) (batch_sound ok104)))) (merge (merge (batch_sound ok112) (batch_sound ok120)) (merge (batch_sound ok128) (merge (batch_sound ok136) (batch_sound ok144)))))) (merge (merge (merge (merge (batch_sound ok152) (batch_sound ok160)) (merge (batch_sound ok168) (merge (batch_sound ok176) (batch_sound ok184)))) (merge (merge (batch_sound ok192) (batch_sound ok200)) (merge (batch_sound ok208) (merge (batch_sound ok216) (batch_sound ok224))))) (merge (merge (merge (batch_sound ok232) (batch_sound ok240)) (merge (batch_sound ok248) (merge (batch_sound ok256) (batch_sound ok264)))) (merge (merge (batch_sound ok272) (batch_sound ok280)) (merge (batch_sound ok288) (merge (batch_sound ok296) (batch_sound ok304)))))))
theorem complete : (Enum.suffixes 1 33360 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33360) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover35
