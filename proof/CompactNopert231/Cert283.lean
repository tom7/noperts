module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 283 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_108 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e0983c3d4aeb131f1af6e67500e7194303333ee19c5e92d3dd46edb8fd5c037c4a1770e8af326d108f8942eb8eed913d4147e2e7386adbd237b9217534e130d87aa4dc23240bca9b59f384985e5b85cdc266a8c2f2abc8e7d11ee6f8942eb89ca1270c2f4a6c17dd2b191a2162a4df5b46450a6ea1ada147f48d267a9358aadaf76530db2ea0eb8b4a19726e125c42ab4655a5b0a2b305d739080d376fc2f281ab2b5f4675f158e9cc2ba00afae401a9334942e2d2865e5dc496d0ab172c3cacca9ae250bac40983c3dbc5756c3cb682dc934a99c8a38798ab271b20daa12492a4e0463026170f52dc0f1d22b68992d05f6b6a9938a30d5c07597b51c59964a4be1b4067d17422454547c6f988255df8d894e58bd46766ee5873b0a962a4bf0f91a36f1961a6d7670b2362df5e2f51832c11a)
    (by decide +kernel)

theorem part_2_3_109 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x74f664d1895ff6ce50af0b38627b58eb44e22f8ea3904f691d86b7437aae3b7278cd7904e935b713b2afd2507de3cad3906295a601c87b92faa05ed4bdd47cf095da7acde9d7cedd407ec27b9899613f27dc7cd79e61f7544f7313282e914f1fca6d78c4eb40262f0f38c1a39ce989ed4bada172cbb7e77368d3407c43570a4b2c758c89489ee6a49695caba5c3796a352313add59d6e94f6520aa97d52e28c52f4df45d4bf165a24625b88fb4518bed755230ade57c3a2175759cadf9d33264313dd33bd04)
    (by decide +kernel)

theorem part_2_3_110 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f3cf3942bc11d6385ea59feeb167d6b339a42a956c59c5e039a4a17782eeedb08b392bd250698b44072a96724bbd5a739097b3672356690aad37bb2d646f4882efc4100f1689cb63163405b266d10652f6a862c544cc2ac69c263b0f67198419a97716d9c6e106695755d568c334aee046d5bd09520ab9e61905ca5795f71a7b8d33905db6760625a30cd497de2fa650e3b7db59a185aea84972d939235c6ccf6ecb0b372432f12e02e48172550a36a25aae518619a5533dcccb52692aa131d878263b0f4ee3e4ad428669564134ced6f861d2e0afed460948c8)
    (by decide +kernel)

end CompactNopert231

end
