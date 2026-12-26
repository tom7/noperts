module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 52 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_203 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20096, 20160, 22016, 22144, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1741fbb448ad7855a854de9a350bc8ab8c069511abda1569c8c4d3730eb98140bdaae825a392e545d7b2792e1c5247882e80650c68e8c142f22b891d2edac2ee314e4d2b24c91e20babf7d71ccc9b0d7559e4105d6a55d2fb647902aae7876020354e4beda5661e4105d4571e22c120dab3997dd96b097904177891d5cd6b2e69c51a7355790bc827481d7264bcf4d63236ecb32823c41762afb7803014afcdc67904175aa854de96250bc8afa415386cde29441e2e1a71217904ebd346b756abc81578a3b73a31ccab6c5b26b047882efb0ce5a61a075c2660bc8275a0a47fa17b003ac7e47aa97ec77476f2082e9d33b914c704571a893723c41762b3e45c018332572c3d95ad2f2082ef147ae745b9958d8b6cda08f105d1b4dca48dd038ad2d88f105d87b0e7c7dc256b767311e20bad1eb93660d4bc4ecf4d631c05e413b1ad6e4c86de3dd31bfac65797b44175a)
    (by decide +kernel)

theorem part_0_0_204 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20096, 20160, 22144, 22272, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xbc36f69502f6ab4ecbf86f6855b14030ae96b1a202f6ab841b3ac8ea17b55b14030ae96b1a202f6ab8885e6e0bce8ee807095516530ef18a15ab702f209dbe2d5571ae9a607d7e70bc8275f419a4178d56b09a5aaddad9dfe0e058f42a1c4f69032c00c54dec6b52bc8157483c429915af0ab0891e6efe3ab96d4ddd3aa48e72b5217904ea4ecd7935704c65c9a47790417630f4f52433d1e4c9cad261e4105d7a63847534e146b8e9f27823c41760a854de9a350bc8af930aae0d99633a2a7c5c4a74a0bc8277f4006f323334b6762287027902e86f666246e7dc5594cf2082eceb8c5f0807024dad719c411e20bad7ac6f2b67e1a846f6a17602f209d8574bbe4aed8e2d99a4b66086afaa958f2082eb45746805f5c38ab08b472d7360759aaa5ed20832c8f3a59c7c65cf555ebba43dc20bad0)
    (by decide +kernel)

theorem part_0_0_205 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20160, 20224, 22016, 22272, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x196855134d)
    (by decide +kernel)

theorem part_0_0_206 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22272, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7190e783a50b46ac00febeceaced1d2bbde5b52f6902e8)
    (by decide +kernel)

theorem part_0_0_207 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22272, 22528, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x72bd49e20ab44b1538a2cd0dd467cf50fbb053617b44ec0b1fd4fdb56ff806dca24a67395b16f1c5eb0be3da4106580abfd9fdec4ed0b53dcb30da13f2324f2b149ac7b4820ca44)
    (by decide +kernel)

theorem part_0_0_208 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22272, 22528, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1ef516e626a15c07323cd7ce3e91d12d01c16d01a1490648e61f69bec8d06b85bf66e38f690620db83d329732a369158ce03991e6c061fe8fec6a3ddbe7528736ed1f9dbaf5e4973e3da4106584bbd2d307bf89bb4d73da15907b7904177000a33ace6f155d85c8f65d4505e413b8ba7cf116ded5af2ccad6e7aa23617904eb5d7224c1a184a09f5ae6080bc8274880527fd87fc06a1fbbb89d6696488d19bd27438a6b4e2d3e710aa8d6941bf7b483106d8bf5cab2a3c82553c07323cdda8cb959216e8f0712a494648f105d69e8d145786e66c6a277904176568db1f4584c279154c8)
    (by decide +kernel)

theorem part_0_0_209 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22272, 22400, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x193b28691ccd9b28ea19f308a826de4105d)
    (by decide +kernel)

end CompactNopert231

end
