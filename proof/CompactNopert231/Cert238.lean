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
    0xee3991e2d4a07b25f67a53bdab520345272b521e737ad07b5d033c5a96a75b08818d8397cbe997a54a031e2d41629a739c098505909de0478a54806d54fab17707149caedacfe2616abd229395c99339329d6b333b52a443668de69690b38a8017253ecdce9ccec1a6702ce2939652e04c482c80b4bcb5dc18da933516d9e10f949a1af19714cd8d38a2c3e0f16a0d284c282c9bed95b3caa95998aaecda61cec48d1235d35c628e299c734c565b4f52c59a61aa05120b22ed11b4aa409a09e23073c4165702c5692bac663ea74a06648de64b80d28a4c597eca7bb04898aac4bcc9a5c66acf26e6f9573adef19acc595b5da0a5b152d0b389dd8f9dcb55a1a714a534e67d46374732ce2f6a2afa2ada82aaa0d5582cae058ad262caa65b18e29127eec54300ca611e7128a4c59536758ea3683b33bc68cce5762a75b47741c66b2badfce7d0a33315d4d4190063d5b19f6a1994b38bdd2a1438459c5530a0b1a32dce71315c903e71eb547d564569686752ce2f7492355a2065ac62ed63e054ee74b70c68b4e5958655989e8cb38b5d6f65acbe674717ed88a3515002582d9670f71dab32a34dcd392d8d609915ed4a0ae40762c95a15c755b5685a19c67a8a9b814b3734f29d2e1dd9a894a34e51bb046130e0b2)
    (by decide +kernel)

theorem part_2_2_79 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7e3557239858a4e90fed67bdb65bb177a45272bb02610164e8d030cb76543c5a96815b4259c5196715584c202ca1daa1cdb12272a52adb2b85669489ca94ad19233e2bee29b6272b50d7409850590135a486d2a32176d70b58e8d3951933e64c37d14255b2fa9da51b41bc6702696d85159553e9a34c6e684a8bb253c6ab85d2db29945662c30cabc9cfb686fbd9c919acaeb15c9db1e071f854b17b9d850bc4bdae73898acc4df2ecee39be2546028d144feac76b1c66b2ba73a70bc8e65944ceba7d95a439bc0fb7ebb563466e316589445b0d85c04f1ad3162f73b11c6074f82b6a052c5666a282b127d79668572d293e3441ce1270caf6ab227fcc6e3951933e588ddaa6d3955a57c89a72a5347c84613080b2)
    (by decide +kernel)

theorem part_2_2_80 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
