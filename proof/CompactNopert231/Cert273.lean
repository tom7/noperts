module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 273 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x32b8263542c92ac436cae018490514ab3cda3b05243c5d189aa33a131c0b221ed604a13d9d0961b6de762be0ed54a282b3ec4f6ad52aea76b9b4e256278c9dc5cbcceba8cb817b356713ad4db35737ae4c2b56713f03c6244)
    (by decide +kernel)

theorem part_2_3_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xcb7f4837235c5a777cec0a7e55c08d8ac4ec8b68eb35e4416a84ed37af58856aaf7d460c5477517c53407085da26e4de4b81c753765b527186d8112dd710e7159c4edb38453ab9862b4bb1d68f24fbcd9d131585d8b139ed8396fce1e8b6a42ec1d19af13c907b6c7d74a393c5c27f75b5230cb3965500e97b948f182d5a9d95805ab5a0b3a7c087fe534b5617a6b8d16d0af9ef2944b5617a498c10)
    (by decide +kernel)

theorem part_2_3_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x174fab06593958c19a541d45a1a2d13b1f0d19f8a04c2e495d944e39dd4bd735001bfa2266317e21e0a7b70421c2896fa69e831735462eb290d980329c1b408bb186d997279dbb96ec45ca30836b6698fa68d105590f57842b8dc75f5d75868c02327af8b41c9a098c9cdd05939a90daf5618f4c4e52bc29900e0f196eb2cdb319ddee58a44195cc1882256f5c7ba8a655145aa0cb0beaa6f64112ca09aa33b36c6b4f3134d836d2bec2ebc4616a44f0b1f169804bab3b5c2897142ecb5f2aeda4c48d285618be09f5d138a44ac3d4c1cfc5ece43452176242b6ddc4a6c550b526744772eb5c236669b551dcca5784c8ad19aab5d649ed5354938836cb5d764c0036431f03c990d82d49dd972acd84c582c9f4ac321454abb033ed985425c14cf934d76a9e4dc6fd84d505f076ccd4d3ee1ed289aa56eb656aba612c353f456719a656a1b228832c8f54134f99e8e24db8ed57d6816a44ec2f5cc321452ac0f6606aafa102d489f1ea334131c0b274760347d69d4e6ec16a44f8f919b672634ef188d3982ec73e169c2b825c82638164c8)
    (by decide +kernel)

theorem part_2_3_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
