module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 214 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_236 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2f772f1142ce2aca5093e11341233395d610fb5412293aac84c5e1e87375eae99dc814b3719d7d971731ccaaba800d6ee6f51ac062ce4674b1c5dea59b52414b5327345cd9f9adb390b46b1a8d40065b640c0059671834c3d613b23238852198558c3834aea35823609bc5f69a9115d82df1dad9dc2c3c00cc886bac8e306a0c5d4b507c8decec2e0858bccedf57b00d529200e63740222b315ddaa17755ea8245662ba18309fa20858ad5773686874b8a165133abdda48a94d88063d670084413eb1192cc594dc6c3400e09e6dd54cd5421324cd0c4c56830e570b3e9254bbba7c0a69c0ae9da8e1d4290c68c156b35853af334e3076143387159f52c4ca8fc0b9744a521e4063460b7436adf394d4111e848ee09be726ddc2c4dc834a3040ed2f2a33b711bee382185b9b5f456dc44a6795306349a34e3068ed8e2)
    (by decide +kernel)

theorem part_2_0_237 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_238 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_239 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x31ccc66d06d4aaba74cf990698946eb74d97155da288162938dd5589b56468b4eec43c653a678b54f86cd5f15cbbdd2506993cad89cc393dc8d10995b6cc2aa5f54c4e37593cb92fdaa17bc122d498728c5f263ccce166603a63dfbb3a62d38a57100985c3c6743b7ab16dd711b0162b8d9560c011fbaafa4cda9288357735640d0b879a1f589d23989ee4a8b06fa01d3393452a6b98017d3f41dae354aec8149a5754d93b614da513af1058967273a58cd0cf18659c9ae8ce5c459b95358a0719d89eb64cca9942e991c4daa010cfd1041c9a57394f89bf0336640ec8e05669028d07ecd91cc515a7d0c8d312eff92aef938e3011b14e6ed89cc515a104c4e1e45932d2c93d3f5418070cda575362a34b5f549072715d2cc2cb4a987538f31fc6db6becf82c9cd14a1c21198f1f28b8da679c72715d3947ac32cdaa9d2bcd9966d54754b5da42cdaa9fa3ca3db9745b0e9955094ddc21b8aaaeea5b2abd34c0ae9942e90a4504)
    (by decide +kernel)

end CompactNopert231

end
