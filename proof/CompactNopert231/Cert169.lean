module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 169 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1605788ac53456aa399ae268ed3f4a430b7a456733b35ad93427c068acead6d4119b479d40b1524eea70d7dd1aae7149ccecbc2e1e5c41fa07e5e880445493ba9b67069ef9d88b9454eb32e2c2e8a94555f8e01b83cfd9d52c19454e80af8353cf9e3c6d559528a5d66bd6f5b8cec537c71754a207427efbb1b4b5113250dd72ccf85d26c677d739fb108ac66b646a461af6f0633a79303839454905b9d4336e4b3b494955c685fa65c5de1ce694b5e5bdcf252412989b953c64fd357b86bcdaaa5118254ef59e652da134b84deba61c54904baad3726050d50bcfae3d87cbad85b02e38a92ec69896b84b8a555d695b7b9473224072f2e16e8d188c9493cae293a8438a552a1b19c5b55446aae17f9d4ccb901150dd0d390c86b398697048b4e57518bdbee83062058b4e574afb533adc2d4326338b962d1bad4f8da8665510ce735373501ca8ad8e38b5272dae6c5103bee64d149d59fbe39a79f762ed691471695d9a739670ed5791ca5d58cca378458cc73ad26369558e6c62e3569a3f441071695e07632b7f1998da954b8b897670d94749149ccebbd6cfea9d4201e758d21af6075c45a728e5734f19716f271498af4f9f3d9acfa88bd9fb85ba3c6ead7ab449a93165098d0594504)
    (by decide +kernel)

theorem part_2_0_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x31158b739f56d18245aa39a55a703da26e8086958d9cc1a26ea97e76c567306d6c462ad54e4f4134e675ca36092668f33c5aa7595c92de0f23f0da266225e35c316acf2b687b2c65fadd5544d519b1e3e7281d805d36858a5549a1d87aa52c5aaa48cd973934caa72a716eb5d9a45a92bae16edceb6b5b1957244175a79685ac71a1f76682989a574d2518ad4dbcb9d0d30bb42966e4ba9a3b5695a9099aacd678b193391432b44dd4531a854555db4c2a34b74a86ebfc6e639b5250cb14c6905e955a71cd470d3fb929dbcad9944eb0e73a185c555cb46ec200dc9cb1356d34d955019352d0e98b4c315ab6124aeda8f41c52575230f4a9aa2555bc38ac7eb1a66e13aeddb15d2a1165d022abfb36f506d52030a72724a3d542c1e4ad044ce8dd502966e48e54f5fbb88b3dc8a122c5174d29a4a195b79765dd6495752c941764f6c2924aaa6ce911fb4c73924aea71d2658dc8ed81851352575e0808f44227a6be50dacdaa7bfe24e494310e52f34e04)
    (by decide +kernel)

theorem part_2_0_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x350a5388f16a5d1ceae4cd0f16aa8a6216ccf14aa1cf992627550b4ddd4c15d8234e51ba96a86de432c968939c72eb50cd436932baec948da939456bc92aa4dcadbbea57246ec68a3956f2d7b1028da72bae758ec6369556a0ead68fd29abd411a939472b4a892bcbfb50ed48dd88e4375934fb8152d28dd8db36a9e16e96db51b0e56c258ce5c6b91cc6d4a5226684)
    (by decide +kernel)

theorem part_2_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
