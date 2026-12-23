module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover28
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (18885378267, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (28549087451, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37139022043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655182043, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45728956635, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46802698459, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47876440283, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18885382363, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (28549058779, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37138993371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655186139, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45728927963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46802669787, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876411611, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28549099739, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37139034331, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (44655194331, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46802710747, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47876452571, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139038427, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655198427, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46802714843, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876456667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655202523, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (45728977115, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46802718939, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876460763, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655195867, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44655199963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655204059, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655200475, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655204571, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (44655205083, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18883281115, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (18883313883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27473281243, ⟨.order, (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (36063215835, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44653084891, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (44653117659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44653150427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (44653183195, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (44653215963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28546961627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28546994395, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37136896219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37136928987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45726830811, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45726863579, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (45726929115, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45726961883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800601307, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29620768987, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (38210703579, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800572635, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46800605403, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800638171, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (46800670939, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46800703707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874343131, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39284445403, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874314459, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874347227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874379995, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874412763, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (47874445531, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948084955, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948121819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948154587, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948187355, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46800602843, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47874344667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948086491, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47874345179, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948087003, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948087515, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18866602203, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (18866634971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18866667739, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27456602331, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28530315483, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (28530348251, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36046536923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37120282843, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27456603867, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36046538459, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36046538971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27471196379, ⟨.order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order)⟩),
  (36061130971, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (44651000027, ⟨(.witness 0x817e87808a9391), (.witness 0x817e87808a938f), .order, .order, .order, .order⟩),
  (44651065563, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651098331, ⟨(.branch .ac 1 1 .order (.witness 0x878280808f9a81)), (.witness 0x87828080919a81), (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (44651131099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36061135067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651004123, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651069659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651102427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (44651135195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651008219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651073755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651106523, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44651139291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46798520539, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46798524635, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47872266459, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (18864505051, ⟨(.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order, .order, .order⟩),
  (18864537819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18864570587, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27454505179, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27454480603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27454513371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36044439771, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36044447963, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (29601992923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38191927515, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39265669339, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847740123, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), (.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), .order, .order⟩),
  (18847772891, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847805659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847776987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (18847809755, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (18847813851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27437744347, ⟨.order, .order, .order, .order, .order, .order⟩),
  (27437748443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36027683035, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def codes : List ℕ := (((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ (b24.map Prod.fst))) ++ (((b32.map Prod.fst) ++ (b40.map Prod.fst)) ++ ((b48.map Prod.fst) ++ (b56.map Prod.fst)))) ++ ((((b64.map Prod.fst) ++ (b72.map Prod.fst)) ++ ((b80.map Prod.fst) ++ (b88.map Prod.fst))) ++ (((b96.map Prod.fst) ++ (b104.map Prod.fst)) ++ ((b112.map Prod.fst) ++ (b120.map Prod.fst)))))
theorem checked : Proved codes := (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (batch_sound ok24))) (merge (merge (batch_sound ok32) (batch_sound ok40)) (merge (batch_sound ok48) (batch_sound ok56)))) (merge (merge (merge (batch_sound ok64) (batch_sound ok72)) (merge (batch_sound ok80) (batch_sound ok88))) (merge (merge (batch_sound ok96) (batch_sound ok104)) (merge (batch_sound ok112) (batch_sound ok120)))))
theorem complete : (Enum.suffixes 1 33304 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 1 33304) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover28
