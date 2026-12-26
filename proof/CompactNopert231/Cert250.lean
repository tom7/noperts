module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 250 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1aace134e15795b1a852e637772dd4063b4a274b6bd10b9a7762cb6a78a78369ca17bcaf9de27e3e3a31eb19823e19f1fddaf394329c8c3828b897ac779bdd15077771cc50cb103224dd5ab47205ab13bd846068bc3cd36fe20b96aa3b3dbbb4ec8b455473c4395385ab51e570aca3ce5aceb62862d5bade5919b00037eeece5af4f31d0fd320a124f84af68f564316e59c91cec6c001a28b56a307544d6a5cb730b56274b89c9d9b6cc2d5ab5bbe8e6e38556fa0e4139c2db2e7656ce3158de8734e60ca9a1d8d937556d0ab1379bc73abfbec7463d5b30b9badaa1065844)
    (by decide +kernel)

theorem part_2_2_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_2_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_121 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x987c3c2d2f2d770616ac6d75d19acc630c4f6a5cd71bdd2416ad589d466b6105ed3b9c37cf1446da6cb9f3c3c71a8cccb5e70ba8065b6d114a41029389ae12304c2e1e6e7474c23e50840196df804dca9133f2d5a8e196ccdfce12e2d0ba6fe2ef800c0e9318c64ebb9544047aeb61d4c6564f88704c00a6c9693985aab26e39b5225544dd79905ab53a6f8cbdb0b720c2d389cfd23474db6a8f2b8235670ba68f1b44ba6b40b566753963ebdf5f45d900632ce1ab105cf7073109d34d556bd04d505d405bfcf4f0666882ea8840985c3c7089a57cb616061a9d1d7482976350b54714a9aec85925d4b9c410516a8f176b1a24696bbea04ef03741c6cc7562d5a8e1ab9e6b31575dc8828a52fdbe8dd3a167985451525d246629795e583545626d8ef8b157129a62355c0989c3c5b4104d338d8cf7d01166d5045c5a2751d828add878da727d4aa0345ab51e4e53e7a55c1f4838a92273dae8d06ed775af669b8aa69c4e7659cd3c576efd1044c5a273a04e7004c2e1e3e218c412293aab9bf0c9a93bb12c3bda10da93bad04c4e1e88fb50932df46b752054c5a70caf992979b94d0fa8e293badb7704ac778d1a58b52271828d113dd00294d81796f5a6fd5633cb812d924e294cee4104570b624a39352e36df071039e5060c4174aaab52718a52e211a)
    (by decide +kernel)

end CompactNopert231

end
