module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 151 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_5 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e6ddca0d103152ecf7cdb3b8e6b8857656cdcbc43c54be6683aa215586f1bdbcdd9dac918251d1e1c317a8d2a5ef7b9ee2daec6e2f248cdea486d8dcb9605e7b38bcaa91ed665f373d0b38a5d8dca70be3a33e670d454a217fc6f9c92f52c64eb86b5721328672526576ef09430aabc7d3c9d1377a51598f15f4eb377fb7b1e15392460b5b98936f6616c7d5488faa4063497c905757c6cab868d6889454ff31f39545c7e396592d0bb1156718796b61496903ac333a7ef92b264b5547bdbfcc2ee9c724aaa26e5c47d15fb99b0a83677ade416745a62cfc0270bb36ba67196716bb1ea1863d2ce11799d692cb7814d7c1c3c9950632a3a0d5d99c1c62caaf6d8e669c158dca078e47f4638ccc5763872e15e5d337bb248b944aff4df3d19bd428c96575b23e16b0f54d3eb15a4aea72e5c469cb8)
    (by decide +kernel)

theorem part_2_0_6 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98cc3dacc57cb228405fd2fa6e7e2ec57a48a5882eb94a3eb34430a16297e6be6928a7b902f4aad17d36ca6144c52b20d6737a05e255544f8453b5cc27b156974c8f6694c41358b7626e5c3970e316b728da712a03aaec93d656fa85ab13ae51a7d67d9a81c773f6734e17bc98cbad74a66f4c46c562774a65f1446ac4ab7376370b77fad469cc575eb2d4f5541b8c50baeccf92f318ab5a962d33a7fae2c130c879c8dd6f28345ab75cf236ab1c56655b9344d135cb9079c6832b8cab8ad67f20dcb2aad470a38711a3b8dee413d8ab9ea7f09a712b1cc691e2277b391a5185d6e1c6ac65bccc1b4e50bdf47c131b87b21556e99f3db2afdb9dc7291eee6aca753f64d3955d49dcc57b0776386ce398aec4e1c469cb8)
    (by decide +kernel)

theorem part_2_0_7 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26330f3573e1b73d13b2a59b44eb2bf2f3038d7e9a741b8dcd2bb212d19c68afed95ef6ee3906e9c7921eb56b759c8baba030dcd292571c384e0075c75ceb2c1850b9a2750f96b3046384bff366bca23bc134bbb87565a849b4bddc2da9ca8d6e69c8295c7e868aa14ee6aa9ab9bef81d5a312ad337ef1a9cc1b73ac673da27f936b1c7b14989ed55472e5cb870e26d4ae736172ce2896efe3334f1bd8c05eeb8a064e4966eda336c807d32c9caaf383a9964e55cab5c5acd4b3ae8b123b6d63c3b64728e567069d7e8711594b2735d72e1b942ec6571a8bedbd2401b952967273ae270d2953a937da11a8da92bae511738d440cd2a9a9f07678c8dfb3094bd60b3185d4dc44e1c34da3e30bfb3e761373a66f0bde66738617747eca31b52175c905cd00a38a605a1cd40206f485d69c469cb8)
    (by decide +kernel)

end CompactNopert231

end
