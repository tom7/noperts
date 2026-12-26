module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 182 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_116 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf3d612661556e3f2ab454c2975f1826170f2b0a9f6f49c669035c2d946c35db86a0923551cd4bcc3352a7815abb3138404d4975971a14c2a1aaa34eb9fbc82266154562080e8142f4a9ffc60989c3cf199a59e8bd4a70366a80c99ca2193802b28d9697d3fe0d2d189d5f7cb7348c2a9700cac427d6c3b15f31c14e43a3b748001d8a39e4c000e9a9250cacdda10d4154d808a28837da0554c2074c68343d0be9e6beb3de335944303a6711862e87de79fa89230ab468407cad5aeccaef4e68ca8ac6095a787f09230a9f2d9d284dac6be01f5cd9e423e01d338ac32978ff09230aaddf10a34203062d17e863ffe4064ce2b182d5d2ee8350c0aa684)
    (by decide +kernel)

theorem part_2_0_117 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2c224a134985eb4ba8de9b72d672c8ccc22681a33c060bd8b50ad46e2b58615a559ce601e6416c6293c92c064c56304b1de8dc4c2c5ab24118eac0a18a956a1fd7a66315a22ec55eae9349da9ad216bcf4ee979680452df4d6eea5cb588075c921045c8b668f1cc86ac8f2f4581d4f74c26ad2795078cd7072899f54ac4174a6aab00eadad040bd42771c20d55515420a9e0a7230a62bd6f4940a25a40e3129c69e4eb335b3014253bb4e1204c4e1e66ba875a14a6ed42f525d219b00e795521defc774060bd4914a166cc551d144b4a9fac631d1f2c60c968152b081cfa63489938c85b2ea879e4bdc9e0309ec50654c54c36104f62a97dbba0d8712aeb7316cc585f02858a13a6024d1fbab74b20117fde2895b89ed48652a665c76a30bda9753a632d4b62eb1bc06292eb05ab52658d0)
    (by decide +kernel)

theorem part_2_0_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1af839b4c320936a42ebd39e332d9866f4bb1d57010fe2a0829b42ea2d0c92ae285ed56316332abba20b4bb402a1bebb32b59d1a4a838a6f6b125d5078b695b1956d513d897634af30cb6c5f740cda57599729c634f4819bdaec5077f42d2690aabec14aa9c619bd2ec6cd336a86310c3208d9944195cd0724d1356ebe8d26d018536a4b2b75b89b653cdc7ba90699c0ad9bd2515a99e90c0e3080e2350bb720305ed48a55b8facc34b8235e20ba96931c7395713670ac279d3e4c028adb8043dac4883692f90a85b3ef44a27b12ea710)
    (by decide +kernel)

theorem part_2_0_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
