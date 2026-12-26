module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 47 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_169 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 20480, 20480, 21504, 16384, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2c10c2f34b1688de703134da5105e6d2882f360e2a09a6ed9a3bbacfc7ae42d3b85e413a36cd5e9d67e3d15d171c2f209dc137de96272a9544f205d2374277699116cf50bc82760bb2fd9bc4155ad3407c4875606db49a723c4174b95ea4f1055703b6a28bf309c132269158b174e5f6531e7719afaba2c923c41762e2a09a6c2052882f35cbd1f91a551bf270629a0e9e53c820bae6a4a02d0e2af9799e4105d2f4d194e28c6b52bc820ba393e73db39bb66523c41760bb2fd9bc4155aebce57e8cd7256065326a4648f105decf99e9a335b3d42f209d8445a04134dc69e53b9d1d4b94cc17904e89eb3bc220afe779796ca080bda275a)
    (by decide +kernel)

theorem part_0_0_170 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 20480, 21504, 22528, 16384, 16512, 16128, 16256, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb0ea13a6e5dca986c17b46eb95ea4f1055f08686d102f12b070fc8fa2c05ae355c0ccc522d2b8fc215f96f6904195a62a25da0f6b76733c820ba0bafe27882abbdb17904aa9ca2f430406bad285ed13a60)
    (by decide +kernel)

theorem part_0_0_171 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 20480, 21504, 22528, 16384, 16512, 16256, 16384, 16128, 16256⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f28170da412ba126479abf363b3c6af205580d3fcdfd4a51fc1de8c91cd38306b09750b52ec7b4820cb4c25aed73a89fc05e4562821fc7e47d7014d5ef6bace5ed105d828bf5df78b3fe7d598c66cd85410adff89760dc7b4820cb1bab25f6c8f205580620027fe18e2cdb699033c9b163825a13c0ae7f6d7b4820ca8e02547b9d2493acf47b89e40ba206ff7f28fff7d2b360eac6cf53a1ed20832cc36827e088048007ff44c66c146b23da2753d09323cd80da0047fb96d0e452c580ecd9a4296d6e1e392c41d7b4820cac8)
    (by decide +kernel)

theorem part_0_0_172 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 21504, 22016, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x131ebbf1c2a179158995fb37902acd3abd82f357f6eb4199cbd5bcae1de4105de26e7206c6dbd898c47882ecda5cdc5104f0aad347054020b6508bed9d621e4105d2ae99b0d7559e20aacb6b734c384ccb35367904174b759636ad5e20aafd46dddc2b6599b1e8dc4f205d23192e51d286414dc931c2f209d887b9b8a23c4155aa5105e6b65b4d13b72430ea54bbc820bba676f494eabedb6732e47882e9f5207833715265c8a4723c4174377ce4b23358d2af2082ec1765fb37882ab46c10c2f371915edde66314ddd91c2f209dd4f7d27586ed9948f105d1f2d1d6999a540bc82761bb36d9bc4155a6eb29804693855f5ba779041748c6964baa3214b94cc17904ec6faf9702673056f2b877904175a)
    (by decide +kernel)

theorem part_0_0_173 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22016, 22528, 16384, 16448, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1caf527882ac35b649bc615604bfc7f2ccb19514300d5cc7345bfd3ee9ed20832b7594ca3b71c38d44a3bc820ba2f6c5e412aba4f5213c2ab98024304ac0ecaece751121c91e20ba772de49d5dbb66523c41744)
    (by decide +kernel)

end CompactNopert231

end
