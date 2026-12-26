module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 179 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x12ca5ad56d534be05e5cf98b07b4f17739cd6099166d4bf4cf1a3f9cdab2aadbd012b4153912962d5bad533784dccab4ca031a2d3ba04c26d6ffcf49b4e67435e28db5cf653b94b183dd65c37164c32ce0f74c58d17713306d3942eecc8f7608e3954e1234fe0ef6d60671695a7285d159a7832b56a98e56ff84d99caeb7b10e4d4cf9a162f6bace689948b38b5d7100985c3cd5d96e3bdd242ce2f6b998c9b5906674a5fd4c7175aa0092ce266bd93cd189c2e2b42ce2a80c66f9514ccb89558b39b54298a245662ba5663402513e62854ce2675c4d7ad25eadc742c5ed73f18cc044aae1a91fda945ca59c5ee93b9ab340ae98250b36a9eac661313878b6e85f5614d382a73b6b20b9141ba0e43eee1cb13ac59269c1c5948cac09343eea40a59c4ceb519e306b08df152d046f321e86e965390020051cc71d1b90c00a8cdee398baa2372bcbd4c10b3899d270e58bb839c4c575a7ec25b024b28534e2574a884)
    (by decide +kernel)

theorem part_2_0_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5ce73684f8982d745cd6ea1456556262a1bebd4c10b1719d692e5837c4aabd1c4ef61a42e5885bc0202f515d78563ac6830c5e575a85cc4593d52d6455cf02c349e554a5f15b9c11f12aae26a4db737c4a97cdf38cd18c19ac5664bb18d0fa8f22c5eab862a458ad52717145b852c5eaa89bb1a85bb34664ca18b96ebcf684f88555f56936ca9d14f9e20aea815f16aca1b1dc4e2cdd5945e553eae65c775ca7383da571d9b16c3d17f1183a4a0d74815b1398b28283f221b5c71882362b316549cca06e5975b029a2e2bb0e690f49b40dfb6033e272bac79e91bb0717acaea6826270f33bb65159556775804cba7244a5f8436716a09e80734e2f716d6978c234cd17a9ea68a884001cade9a942afa99ad0e45068bdc595d6e6761939a7358bdc574960c892a531fd50601cb1719d095a83464f6d66052c5e6754f2ba4b643085945ee95a07be48593d568948332ce4a9e02a69964f54babd64f8955710e3ab71962f55a8a0)
    (by decide +kernel)

theorem part_2_0_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3897b733b40ab42f3dee39ba270baab25aab0d70daa0858bda78bba8ce1d90cb65294102d395d22e1a64a948205ab33a92a1924e212968e31ddcf1695d3dc2004a0e13814d16add47e7aa74d660a570f92990c58bdab95c41cce109a754bf84ed0aae8a7e886b3046c4e573aa8ce11708c60cd350ed285d2e3ec96d0abc92c0ab52034b8ed9ab305d293b52661ccb6bef131e2d0bac9d275ef22635b018316add485989e0b677a4303efa80e2bc266c567286d710)
    (by decide +kernel)

theorem part_2_0_108 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_109 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
