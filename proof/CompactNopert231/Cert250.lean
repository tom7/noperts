module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 250 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6ab384d3855e56c6a14b98dddcb75018ed289d2daf442e69dd8b2da9e29e0da7285ef2be7789f8f8e8c7ac6608f867c7f76bce50ca7230e0a2e25eb1de6f74541dddc731432c40c893756ad1c816ac4ef61181a2f0f36ebd082d5aa8ecf6eed3b22d1551cf10e54e16ad4795c2b28f396b3ad8a18b56eb796466c000dfbbb396bd3cc743f4c828493e12bda3d590c5b9672473b1b00068a2d5a8c1d5135a972dcc2d589d2e272e5d082d3ab5bbe8e6e38556fa0e4139c2db2e7656ce3158de8734e60ca9a1d8d937556d0ab1379bc73abfbec7463d5b30b9badaa1065844)
    (by decide +kernel)

theorem part_2_2_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_2_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_121 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130f8785a5e5aee0c2d58daeba33598c6189ed4b9ae37ba482d5ab13a8cd6c20bda77386f9e288db4d973e7878e3519996bce17500cb6da2294820527135c2460985c3cdce8e9847ca108032dbf009b952267e5ab51c32d99bf9c25c5a174dfc5df00181d26318c9d772a8808f5d6c3a98cac9f10e098014d92d2730b5564dc736a44aa89baf320b56a74df197b616e4185a7139fa468e9b6d51e57046ace174d1e368974d6816accea72c7d7bebe8bb200c659c35620b9ee0e6213a69aaad7a09aa0ba80b7f9e9e0ccd105d5108130b878e1134af96c2c0c353a3ae9052ec6a16a8e29535d90b24ba9738820a2d51e2ed63448d2d77d409de06e838d98eac5ab51c3573cd66fbc4871525c268dd3a167985451525d246629795e583545626d8ef8b157129a62355c0989c3c5b4104d338d8cf7d01166d5045c5a2750e845f05c6ed6824e8920447d01a2d5a8e2b3808cf4ab83e90715244e7b5d1a0ddaeeb5ecd37154d389cecb39a78aeddfa20898b44e7409ce00985c3c7c431882452755737e1935277625877b421b52775a0989c3d11f6a1265be8d6ea40a98b4e195f3252f3729a1f51c52775b6ee0958ef1a34b16a44e3051a227ba00529b02f2deb4dfaac6797025b249c52942320c23e88209a91b8d57071039e5060c4174aaab52718a52e211a)
    (by decide +kernel)

end CompactNopert231

end
