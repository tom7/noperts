module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 178 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_99 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xa8d9a4977b04635427480dba0ae1aa64ce281c2da60d2db94097c09ac5a836f002f1e9ff09a712af396c269c4ac4ba8dc3916d0aa67472b8205ab56152d9be6826ad5184d9876f78205a713aa4339e6269d52ea5c6797222c580c169c4ec72513c36b99da057255b9a681e95f56aca17546988a72d2e4761280bfd519697cde4f37a5761da8a29d676d77ba54d10413b73562f2fb82eb2d94c289ec53fd1c66a7447b9e95209ec53a7a7fb269c4ac659e38ee7986ad1012fe6aca62c419599d320b56aa3be6ec4516d0ab2548e64bde5c1edaa01b2c219c4f62832b34ddbafb9bda20ba8e88a09a6c4bf6e2c914f30a27b58e87c888b3898300e32d44ed5882ec69c8)
    (by decide +kernel)

theorem part_2_0_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26184b36aadb753cfc052afa9a716ba9b2da69dac03ae63316716bad8a2c22cdaaae758a44ca9670554ce5b09a72ab05cc09821a6d55cbc848742bad2d153712967069e58804c1e1e632b16e35c9a46672b3c746404c10b327e2e012816858c69694b38a19fda3447b3e00946e96a8f2673e695b007b2aa29059c5261d3e486671e7971bec7669199caec2ed3e2302fc6eb1598aea4d9303f1eca40a58acce8bf7d58c514946eb8826130f3708752b5230da6462cda7750c25994ea614aa0b4b3026b980c59b4cec573cfb31c4a9381f1d907bda7f490d38b5d8e450b1bd23ce25748ba1ded2cd62c4cad5f39bd289cc575c4e04)
    (by decide +kernel)

theorem part_2_0_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6d5926a4a732223d65760334e510257f9c361dd52da520a95a7ca53d2ecd90c5ed2cb5815ed47f4ce729416c4bb573ead5942e92b412c13299ab55a6402793344651e850b9e2d2ba2d3afdf8c716acaea8ad76cbaa73ac18569ca277f9e814a8c0797aab34e50bb3416e42862d81a6c201dab285dbf4bc200472af93da75c94775946bab50a6ace62cacd620a1c8e7ae450b56575c28490caf6aae270026130f2f59cb878c754ca18bcad31a9c9335251053850d8aa53be58b17b5713736f33ca71d6728b2c35c8072c5e676551312ce2f75a5f792833456a84c261e798a4e9c3b6c72c56931c9c2b0f2e659c52666cd3544eaae10d17aaa16f1162f5550d8962f54911fdf947c8aad1d0ae2555a20cc87917780e3664475c4c575c51ca1dc7fc28bda175b0ab138ee9c8d7acadf4df371b788317aa793167d2162f5538dbc458bd56a859c28acaa84c3e1e62e603996d58ba4cd2e64634e2e2ca294c05780eae478f72780c59c5669526765a5750a5ba99418d1795d9067097132a027b8020b2368f85712aad99c4915aad451cb972e04)
    (by decide +kernel)

theorem part_2_0_103 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
