module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 62 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_256 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22496, 22528, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x33c0e88e84766bc2ae381c12cf8ccd7855f405be3be8b67ae3282f72b9e07447423b35e157110bcd88d73761850bdaaac37b056a62e5b664f42c77cd2d2ff1e4105dc1496575b0b6e6c71a9d93644f205d7d066905e355ed41a3cd7b5f5b84d8a3fb6c1b6585e413b17419a4178d568716b0c7b188c86895841)
    (by decide +kernel)

theorem part_0_0_257 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22464, 22528, 16392, 16400, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21123cd)
    (by decide +kernel)

theorem part_0_0_258 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20048, 20064, 22464, 22528, 16384, 16400, 16368, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6381c1c3114c17b55)
    (by decide +kernel)

theorem part_0_0_259 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20064, 20096, 22464, 22528, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19c1db8c06a17b55)
    (by decide +kernel)

theorem part_0_0_260 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22400, 22528, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10c2adaed98305ed55e4098edd542f22b8a230e7867400cffebff6eacce7d1c8bbc32e545b5a27b481958)
    (by decide +kernel)

theorem part_0_0_261 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22272, 22528, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xdcd5f3923c8157142c61c3e4045ff0ff27664d2633ced8994463b04f69032b)
    (by decide +kernel)

theorem part_0_0_262 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20096, 20224, 22272, 22528, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1841b3ac8ea17b55)
    (by decide +kernel)

theorem part_0_0_263 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22528, 16448, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x16b5d376ccad7855)
    (by decide +kernel)

theorem part_0_0_264 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20224, 20480, 21504, 22528, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf703134d)
    (by decide +kernel)

theorem part_0_0_265 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 20480, 21504, 22528, 16512, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xfcc0f89877305e4565ce1acc2d1ab82d16ace02880baff45fd93bf3961f15c9c9cd27f9237c27b481943)
    (by decide +kernel)

theorem part_0_0_266 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16640, 16896, 15872, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7c54545c7c982f22b33ce2f4205ed5674b551c2f343)
    (by decide +kernel)

theorem part_0_0_267 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 22528, 24576, 16384, 16896, 15872, 16384, 15360, 15872⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b916c36904ad9c146e06043fc7f2907aec24a1bda47679b6d09fbe623daaca36323cd519de63aa4f176da10284e10f196e40a394f69061963cf173b9e89211e2c6b8bfd8d5e1ed20c32c33ebdb9d2491db1b83952c93bda4186582f7e87d857fed7b5e49475157e6bcb749b3b7b4820cb0cc7ccbd55a817829d91d65db0d8e66762e68978f6904195986df37a94ff92ee30db02adb0b6a6b97b4820cb241d9ad0d9e7075c9815bcee5ded18832b84d9f637bf1cefa17e41f3b0990fa041be6acca583d7b4830ca118c7a7670ab953662a273a49277b4830cba346479b4ecad4e2e474eb0f98e17b44ebe1e0b27154a505b5eb4dd8fd7d37ab92d87b483106d0cce2df6b8ab2584f22a98)
    (by decide +kernel)

theorem part_0_0_268 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 22528, 24576, 16384, 16896, 15872, 16128, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21ad764de30ab5975f6ad89b05ed572d419db9bcd176171dc2f689d50e9f1bcf76d32e32102574cbd87694a8b4f69061961cf97a38aa528202caf2cfc2d0a1ed20c32ea9b1c985e356214f79790afdb60f56e14f2a76c8458d66384795a9e1db79e3da418836975fc4f105570fce022ecdc5108f185d084)
    (by decide +kernel)

theorem part_0_0_269 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 18944, 22528, 24576, 16384, 16640, 16128, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7dd4be83e8bda38c8da24eb327473f63ed0de82065705803d911188f0ab8019c34b7531e9d4aa76eb28a82f20dded444a5ea7689148f185d8bd091b5b24c8f185d65bd99155b55e41abd2018cad8ecf1a91e30baed8a74c479aa7f68cad8c6b52bc830bacc)
    (by decide +kernel)

end CompactNopert231

end
