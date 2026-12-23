module
public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration
@[expose] public section
namespace TriangularDuopyramid.Packed.Cover08
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def b0 : Batch := [
  (28147187995, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737122587, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945114907, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45327057179, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400799003, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46535049499, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47474540827, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743009051, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩)]
theorem ok0 : runBatch b0 = true := by decide +kernel
def b8 : Batch := [
  (28147192091, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737126683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945086235, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327061275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400803099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474544923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608762651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742980379, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok8 : runBatch b8 = true := by decide +kernel
def b16 : Batch := [
  (28147200283, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737134875, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37945127195, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46400811291, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47474553115, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47743021339, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (36737138971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37945131291, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok16 : runBatch b16 = true := by decide +kernel
def b24 : Batch := [
  (45327073563, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46535065883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474557211, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608807707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743025435, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327077659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400819483, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474561307, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok24 : runBatch b24 = true := by decide +kernel
def b32 : Batch := [
  (47608811803, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47743029531, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28147201819, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327071003, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400812827, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737140507, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327075099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474558747, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok32 : runBatch b32 = true := by decide +kernel
def b40 : Batch := [
  (46400821019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474562843, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36737141019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327075611, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400817435, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474559259, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45327079707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474563355, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok40 : runBatch b40 = true := by decide +kernel
def b48 : Batch := [
  (45327080219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400822043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474563867, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28146925851, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28146958619, ⟨.order, .order, .order, (.witness 0x80808180818182), .order, .order⟩),
  (36736860443, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (36736893211, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810667803, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok48 : runBatch b48 = true := by decide +kernel
def b56 : Batch := [
  (45326795035, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45326827803, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400536859, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46400569627, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47474278683, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47474311451, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474344219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474376987, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩)]
theorem ok56 : runBatch b56 = true := by decide +kernel
def b64 : Batch := [
  (27207405851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35797340443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944824091, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37944856859, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44387275035, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46534758683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608500507, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47608533275, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok64 : runBatch b64 = true := by decide +kernel
def b72 : Batch := [
  (47608598811, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28415394075, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (44521488667, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46669005083, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (28415365403, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (37005299995, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37005332763, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38079107355, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩)]
theorem ok72 : runBatch b72 = true := by decide +kernel
def b80 : Batch := [
  (44521492763, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (45595234587, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46668976411, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (47742718235, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (47742751003, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742783771, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742816539, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37139546395, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok80 : runBatch b80 = true := by decide +kernel
def b88 : Batch := [
  (44655706395, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (45729480987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803222811, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876964635, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139517723, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38213325083, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655710491, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729485083, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok88 : runBatch b88 = true := by decide +kernel
def b96 : Batch := [
  (46803226907, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876935963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877001499, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47877034267, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655718683, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46803235099, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (47876976923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863698715, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok96 : runBatch b96 = true := by decide +kernel
def b104 : Batch := [
  (46937440539, ⟨.order, .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (48011182363, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863670043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937411867, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011153691, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011219227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011251995, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011194651, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok104 : runBatch b104 = true := by decide +kernel
def b112 : Batch := [
  (28415395611, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521490203, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (46669006619, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139547931, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655707931, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), (.witness 0x80808180818182), .order, .order⟩),
  (47876966171, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655720219, ⟨(.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, .order, .order⟩),
  (46937442075, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok112 : runBatch b112 = true := by decide +kernel
def b120 : Batch := [
  (48011183899, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37139548443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655708443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45729483035, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46803224859, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876966683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655720731, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863700763, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok120 : runBatch b120 = true := by decide +kernel
def b128 : Batch := [
  (48011184411, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45863701275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46937443099, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48011184923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28144828699, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (28144861467, ⟨.order, .order, .order, .order, (.witness 0x80808180818182), .order⟩),
  (36734763291, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (36734796059, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok128 : runBatch b128 = true := by decide +kernel
def b136 : Batch := [
  (36734861595, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (45324697883, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (45324730651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45324796187, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (45324828955, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398439707, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (46398472475, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398505243, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok136 : runBatch b136 = true := by decide +kernel
def b144 : Batch := [
  (46398538011, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (37942726939, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (37942759707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37942825243, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46532661531, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (46532792603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472181531, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47472214299, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok144 : runBatch b144 = true := by decide +kernel
def b152 : Batch := [
  (47472247067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472279835, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (47472312603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (39016567067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606403355, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606436123, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606501659, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47606534427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok152 : runBatch b152 = true := by decide +kernel
def b160 : Batch := [
  (47740649755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740621083, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740653851, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740686619, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740719387, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740752155, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546021659, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, (.witness 0x80808180818182), .order⟩),
  (48546054427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok160 : runBatch b160 = true := by decide +kernel
def b168 : Batch := [
  (48680276251, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814493979, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398441243, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (46398506779, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398539547, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472183067, ⟨(.witness 0x80808180818182), (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order, .order, (.branch .ac 1 1 .order (.witness 0x80808180818182)), .order⟩),
  (47472248603, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472314139, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok168 : runBatch b168 = true := by decide +kernel
def b176 : Batch := [
  (47740651291, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (48546023195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546055963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472183579, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472249115, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472281883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472314651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740651803, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok176 : runBatch b176 = true := by decide +kernel
def b184 : Batch := [
  (48546056475, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546024219, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48546056987, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128215323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36718149915, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791891739, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37926113563, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28128216859, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok184 : runBatch b184 = true := by decide +kernel
def b192 : Batch := [
  (36718151451, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791893275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36718151963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791893787, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28146675995, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (36736610587, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (37810417947, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (46400287003, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 .order (.witness 0x7f7e878091948e)), (.witness 0x817e878093948c), .order, .order⟩)]
theorem ok192 : runBatch b192 = true := by decide +kernel
def b200 : Batch := [
  (46400352539, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474028827, ⟨(.witness 0x80808180818182), .order, (.branch .ac 1 1 .order (.witness 0x847f878091948e)), (.witness 0x8580868093948c), .order, .order⟩),
  (47474094363, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474127131, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .ac 1 1 .order (.witness 0x87818480979781)), (.witness 0x87828280979781), .order, .order⟩),
  (36736614683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37810422043, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326549275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400356635, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok200 : runBatch b200 = true := by decide +kernel
def b208 : Batch := [
  (47474032923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474098459, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474131227, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45326553371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400295195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46400360731, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474037019, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47474102555, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok208 : runBatch b208 = true := by decide +kernel
def b216 : Batch := [
  (47474135323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37005082907, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45595017499, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742501147, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44521247003, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45595021595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46668763419, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47742505243, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok216 : runBatch b216 = true := by decide +kernel
def b224 : Batch := [
  (44655464731, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47876722971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (44655466267, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28144566555, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (28144599323, ⟨.order, .order, .order, .order, (.branch .bd 1 1 .order (.witness 0x80808180818182)), (.branch .bd 1 1 .order (.witness 0x80808180818182))⟩),
  (36734501147, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (36734533915, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36734599451, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩)]
theorem ok224 : runBatch b224 = true := by decide +kernel
def b232 : Batch := [
  (45324435739, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (45324468507, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45324534043, ⟨(.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (45324566811, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29218373915, ⟨.order, .order, .order, (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182))⟩),
  (46398177563, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182), (.witness 0x80808180818182)⟩),
  (46398210331, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), .order, .order, .order⟩),
  (46398243099, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok232 : runBatch b232 = true := by decide +kernel
def b240 : Batch := [
  (46398275867, ⟨(.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (37808251163, ⟨.order, .order, (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), (.branch .ad 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) (.witness 0x80808180818182)), .order, .order⟩),
  (37808316699, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37808349467, ⟨(.branch .ac 1 1 (.witness 0x80808180818182) .order), .order, (.branch .bd 1 1 (.branch .ac 1 1 (.witness 0x80808180818182) .order) .order), (.branch .bd 1 1 .order (.witness 0x80808180818182)), .order, .order⟩),
  (46398185755, ⟨.order, .order, (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), (.branch .ad 1 1 (.witness 0x80808180818182) (.witness 0x80808180818182)), .order, .order⟩),
  (46398251291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398284059, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46398316827, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok240 : runBatch b240 = true := by decide +kernel
def b248 : Batch := [
  (38882050331, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471919387, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471952155, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471984923, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472017691, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47472050459, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38882091291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471993115, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok248 : runBatch b248 = true := by decide +kernel
def b256 : Batch := [
  (47472058651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47471931675, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47471997211, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47472029979, ⟨(.branch .ad 1 1 (.witness 0x80808180818182) (.branch .ac 1 1 (.witness 0x80808180818182) .order)), (.branch .ad 1 1 (.witness 0x80808180818182) .order), (.branch .ad 1 1 .order (.branch .ac 1 1 .order (.witness 0x80808180818182))), (.branch .ad 1 1 .order (.witness 0x80808180818182)), .order, (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (47472062747, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545726747, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545759515, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ad 1 1 .order (.witness 0x80808180818182))⟩),
  (48545792283, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok256 : runBatch b256 = true := by decide +kernel
def b264 : Batch := [
  (48545767707, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545800475, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48545804571, ⟨.order, .order, .order, .order, .order, .order⟩),
  (29486813467, ⟨(.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order), (.branch .ad 1 1 .order .order)⟩),
  (46666617115, ⟨(.witness 0x80808180818182), .order, (.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order⟩),
  (46666682651, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46666715419, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740387611, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok264 : runBatch b264 = true := by decide +kernel
def b272 : Batch := [
  (39150489883, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740391707, ⟨(.witness 0x80808180818182), (.witness 0x80808180818182), .order, .order, .order, .order⟩),
  (47740490011, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47740399899, ⟨(.witness 0x80808180818182), .order, .order, .order, .order, .order⟩),
  (48814129435, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814166299, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814199067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48814231835, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok272 : runBatch b272 = true := by decide +kernel
def b280 : Batch := [
  (39284707611, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874576667, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874642203, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874674971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874707739, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47874617627, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948347163, ⟨.order, .order, .order, .order, .order, .order⟩),
  (48948449563, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok280 : runBatch b280 = true := by decide +kernel
def b288 : Batch := [
  (48948348699, ⟨.order, .order, .order, .order, .order, .order⟩),
  (49082601755, ⟨.order, .order, .order, .order, .order, .order⟩),
  (49082634523, ⟨.order, .order, .order, .order, .order, .order⟩),
  (49082667291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28127953179, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36717887771, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791629595, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37791637787, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok288 : runBatch b288 = true := by decide +kernel
def b296 : Batch := [
  (28396392731, ⟨.order, .order, .order, .order, .order, .order⟩),
  (35912581403, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36986327323, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38060069147, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37120545051, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38194286875, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28142481691, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩),
  (36732416283, ⟨(.branch .ad 1 1 .order (.witness 0x80808180818182)), (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩)]
theorem ok296 : runBatch b296 = true := by decide +kernel
def b304 : Batch := [
  (36732514587, ⟨(.branch .ad 1 1 (.branch .bd 1 1 (.witness 0x80808180818182) .order) .order), (.branch .ac 1 1 (.branch .bd 1 1 .order (.witness 0x80808180818182)) .order), .order, .order, (.branch .ac 1 1 .order (.branch .ad 1 1 .order (.witness 0x80808180818182))), .order⟩),
  (45322449179, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322481947, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36732420379, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36732518683, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322354971, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322453275, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322486043, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok304 : runBatch b304 = true := by decide +kernel
def b312 : Batch := [
  (45322359067, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322457371, ⟨.order, .order, .order, .order, .order, .order⟩),
  (45322490139, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37806227739, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396162331, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396227867, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396100891, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396166427, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok312 : runBatch b312 = true := by decide +kernel
def b320 : Batch := [
  (46396199195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (46396231963, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47469842715, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47469908251, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47469973787, ⟨.order, .order, .order, .order, .order, .order⟩),
  (47738310939, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28125856027, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36715790619, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok320 : runBatch b320 = true := by decide +kernel
def b328 : Batch := [
  (36715802907, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37789532443, ⟨.order, .order, .order, .order, .order, .order⟩),
  (37789544731, ⟨.order, .order, .order, .order, .order, .order⟩),
  (38863286555, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28109062427, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28109095195, ⟨.order, .order, .order, .order, .order, .order⟩),
  (28109099291, ⟨.order, .order, .order, .order, .order, .order⟩),
  (36699033883, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok328 : runBatch b328 = true := by decide +kernel
def b336 : Batch := [
  (37772775707, ⟨.order, .order, .order, .order, .order, .order⟩)]
theorem ok336 : runBatch b336 = true := by decide +kernel
def codes : List ℕ := ((((((b0.map Prod.fst) ++ (b8.map Prod.fst)) ++ ((b16.map Prod.fst) ++ ((b24.map Prod.fst) ++ (b32.map Prod.fst)))) ++ (((b40.map Prod.fst) ++ (b48.map Prod.fst)) ++ ((b56.map Prod.fst) ++ ((b64.map Prod.fst) ++ (b72.map Prod.fst))))) ++ ((((b80.map Prod.fst) ++ (b88.map Prod.fst)) ++ ((b96.map Prod.fst) ++ ((b104.map Prod.fst) ++ (b112.map Prod.fst)))) ++ (((b120.map Prod.fst) ++ ((b128.map Prod.fst) ++ (b136.map Prod.fst))) ++ ((b144.map Prod.fst) ++ ((b152.map Prod.fst) ++ (b160.map Prod.fst)))))) ++ (((((b168.map Prod.fst) ++ (b176.map Prod.fst)) ++ ((b184.map Prod.fst) ++ ((b192.map Prod.fst) ++ (b200.map Prod.fst)))) ++ (((b208.map Prod.fst) ++ ((b216.map Prod.fst) ++ (b224.map Prod.fst))) ++ ((b232.map Prod.fst) ++ ((b240.map Prod.fst) ++ (b248.map Prod.fst))))) ++ ((((b256.map Prod.fst) ++ (b264.map Prod.fst)) ++ ((b272.map Prod.fst) ++ ((b280.map Prod.fst) ++ (b288.map Prod.fst)))) ++ (((b296.map Prod.fst) ++ ((b304.map Prod.fst) ++ (b312.map Prod.fst))) ++ ((b320.map Prod.fst) ++ ((b328.map Prod.fst) ++ (b336.map Prod.fst)))))))
theorem checked : Proved codes := (merge (merge (merge (merge (merge (batch_sound ok0) (batch_sound ok8)) (merge (batch_sound ok16) (merge (batch_sound ok24) (batch_sound ok32)))) (merge (merge (batch_sound ok40) (batch_sound ok48)) (merge (batch_sound ok56) (merge (batch_sound ok64) (batch_sound ok72))))) (merge (merge (merge (batch_sound ok80) (batch_sound ok88)) (merge (batch_sound ok96) (merge (batch_sound ok104) (batch_sound ok112)))) (merge (merge (batch_sound ok120) (merge (batch_sound ok128) (batch_sound ok136))) (merge (batch_sound ok144) (merge (batch_sound ok152) (batch_sound ok160)))))) (merge (merge (merge (merge (batch_sound ok168) (batch_sound ok176)) (merge (batch_sound ok184) (merge (batch_sound ok192) (batch_sound ok200)))) (merge (merge (batch_sound ok208) (merge (batch_sound ok216) (batch_sound ok224))) (merge (batch_sound ok232) (merge (batch_sound ok240) (batch_sound ok248))))) (merge (merge (merge (batch_sound ok256) (batch_sound ok264)) (merge (batch_sound ok272) (merge (batch_sound ok280) (batch_sound ok288)))) (merge (merge (batch_sound ok296) (merge (batch_sound ok304) (batch_sound ok312))) (merge (batch_sound ok320) (merge (batch_sound ok328) (batch_sound ok336)))))))
theorem complete : (Enum.suffixes 0 33296 == codes) = true := by decide +kernel
theorem proved : Proved (Enum.suffixes 0 33296) := by
  rw [eq_of_beq complete]
  exact checked
end TriangularDuopyramid.Packed.Cover08
