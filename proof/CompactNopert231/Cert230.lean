module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 230 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_48 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c2e1e23aac82ef7821e2d5b5cf464130b87be79c28a8e979df6d7e79c28ad477526c6ee126274bfae56cf3d1a4d75e007ce1f7c2f85ee0094c9683c5c00bce0c63ca55419e2d5b9d27c131387931c9227ad60878b56e7b5f2813138788c8d2ec43c52a741f26a45eda94e02aecc58f15a5ceb3394fbcd8d323a9ea6703b51eb18e294b9ef826170f2d397c9eccb10f14a1d4c4617d420e254bc4d1b27e00708534c0a38a4ee74b19c268cdc295ef6f55fa2d9fa19d3735386002e2941872b04581c46a0d269f5fa18b0e2d49658c4)
    (by decide +kernel)

theorem part_2_2_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_2_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1f99c23c54af936e8e5544b758a86b316d663c367b35646908f8071c5497bdfab07a6888f14abed7199cb6314a2a49dd5e8bb899933c5a975c94f3cd90e2a5daae437b665fbca5ac66756b257e74ca2a3cee3b5a2b32c41e878a554e41f7c938f08ac38a567f738ae155afe6e0878ad2eff318a7221ae9029e2954913441a72fe5b4006684dec7ba36e52de93241c72b2cf896934a8a26515bb1753b0736178d15a55598647a3913b64b19153a69456934ad952a7675bd53b32ecf0b751ca88d0f28a50735aaf67f12e48a0cacb23fcaf75343eb1498aec884)
    (by decide +kernel)

theorem part_2_2_52 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f3ced81d2545a177e4c1317878262f0f0fcfa419e2b55a6732191ccf1689d2daf31349aa2159c9b5a734d73be6d14955e8631740d29430d9a062d4bae52859b0d61c817ad4ec68d0322c7e9d44968b4c17bd78d49c0c57235415bd2e7b90a6c715056f9340874dd9d3a0539cf24adccc18bd4694b810e4d8895c3dc6baa06d5a142d509d2bd16584466a8982e9672ce4ea9e6d89c4eb298b62254a56a46135c0d96d174a5233626106522e1ff1972678b52e977655bb0a7259d066be4b362730a52dc5131c0fb02e78fd9b460c5277ddcce098ec3c131d879e7ac23c52bbb5f37a5b08b16aeda665e6b0b91b112ad7d75f9d5cc5149dd6131d8795690b32746caa5b3c60e983169852a9b4d2895ca6011187bfe50e87944d916b80c5aa316d2b7d1cfcd5dc3da58a8c27616d32f1e48b599c76145a675e9b755ca06ad09ba68a4e276d27685e5be2a9da1c97c819de293985297128e404c5e1e5dc4a67570184d32cea6762f0932ef74922a309dfabe3bb1c88715195f4be80444ee93b55b529a2b4bbdc46b8b01f3b4d6401e6da9c2fd979e88ad2714b6350d7540fbfc2c56933b3b9057646fbfdac56933a8a177cc833c54ac6826370f6e3c3deab9c52733ddd7ce8440f762f0434a2a74ef71e0fc5e4869452eb484)
    (by decide +kernel)

theorem part_2_2_53 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
