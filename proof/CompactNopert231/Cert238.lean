module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 238 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_78 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x779ce46478b52ee4becf4a77b56a4068a4e56a43ce6f5a0f6ba0678b52d4eb611031b072f97d32f4a94063c5a82c534e738130a0b213bc08f14a900daa9f562ee0e29395db59fc4c2d57a45272b932672653ad66676a54886ce50b38d0c659c58ea53ecdce9ccec1a6702ce2939652e04c482c80b4bcb5dc18da933516d9e10f949a1af19714cd8d38a2c3e0f16a0d284c282c9bed95b3caa95998aaecda61cec48d1235d35c628e299c734c565b4f52c59a61aa05120b22ed11b4aa409a09e23073c4165702c5692bac663ea74a06648de64b80d28a4c597eca7bb04898aac4bcc9a5c66acf26e6f9573adef19acc595b5da0a5b152d0b389dd8f9dcb55a1a714a534e67d46374732ce2f6a2afa2ada82aaa0d5582cae058ad262caa65b18e29127eec54300ca611e7128a4c59536758ea3683b33bc68cce5762a75b47741c66b2badfce7d0a33315d4d4190063d5b19f6a1994b38bdd2a1438459c5530a0b1a32dce71315c903e71eb547d564569686752ce2f7492355a2065ac62ed63e054ee74b70c68b4e5945a715fb58dd1395d6f65acbe674717ed88a3515002582d9670f71dab32a34dcd392d8d609915ed4a0ae40762c95a15c755b5685a19c67a8a9b814b3734f29d2e1dd9a894a34e51bb046130e0b2)
    (by decide +kernel)

theorem part_2_2_79 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3f1aab91cc2c527487f6b3dedb2dd8bbd229395d813080b274681865bb2a1e2d4b40ad82610165096714659c5509840593876a8736c489ca94ab6cae159a52272a52b4648cf8afb8a6d89cad435d0261416404d6921b4a8c85db5c2d63a34e5464cf9930df450956cbea76946d06f19c09a5b61456554fa68d31b9a12a2ec94f1aae174b6ca651598b0c32af273eda1bef672466b2bac57276c781c7e152c5ee76142f12f6b9ce262b3137cbb3b8e6f895180a34513fab1dac719acae9ce9c2f239965133ae9f65690e6f03edfaed58d19b8c59625116c3617013c6b4c58bdcec47181d3e0ada814b1599a8a0ac49f5e59a15cb4a4f8d1073849c32bdaac89ff31b8e5464cf962376a9b4e5545ef1a2a9cc2e395a896c84613080b2)
    (by decide +kernel)

theorem part_2_2_80 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
