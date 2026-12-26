module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 187 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_135 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7d35d61c9349553a6d9a2eded18299dd50c9e92caddc4292bdaf478ae06356f6a558ec29bda90da5b160cd682ba9d4ef0166e49052a5e2a7d4205721f0b9c57cd220cae87eeb7209e9551333c89330aae3ce707e208e289602b8eb94500dc6855a4196f21af6e9dae6a64f8724a3106d800acdc65ab497d4a2d27a048200913dc9781f3ee2e0a407476069550274c74a6793613dc9286d91aacd4df6a82066954b4e1abacec2aa5725578815fa6632cdc9762cfba3ab758cbca59b92ec719b6730a92a9725f107b176205ea2bac979871f9286dd52cdc9766e337d1bca1559fd35b4eee0997924aaae29e3d9ad35e496ed34942ec40ed8b736ef727813e6b9614dc92cd23a73883d0c302dbd4a97144f43b6077b5a17f12fbd968193d259a798cd0)
    (by decide +kernel)

theorem part_2_0_136 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_137 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_138 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6058347266f7ad40f485d766c45c98554e2ab371a0632936ae4d4f741b2a7248254d3981ef4faab0699c0a19c94995364fad1e67d5b27a2a2918658e47ff2cc2f4a52d7cccce1f0933505d68d4e54d8bb9ea920519ef99d340d38bd2505abdaf72b08ea9ecb1953885d43a58b5ad2b5e32a66103b1c3dbd19ec0c6b60509f01a335a8b2b93583c264b350aa9452ec45d37d420c2e7e591f5945492cadeed75e685017568f6c94e74f29a9209620d1493d9d91e4f92ca88c2ea3c2cb2ec9aa510bad236174246ed1d3d7a31004827153a5149a4e2ec9aa230ba8927a985aaf41c54974c8d8d34d5bbc17f802433529246bcf5bf6a87f295c56929a92195d5f1a0c3352ad2f566b41657038f58de752866a48c1698d0a1a79b2dcc2ecd42d5a5d7291d4876fd90a69a2be860bdab4ca2175cd5581e86a50b54775c57956e20bdaa762331aca2ac9ec50bda97445748a0fc75502f6a9a9913a16e4c598942f5262667069c38e57040bd2ab13a8415a553b5410b73b35402861747273c962ec6dd4302a1b9472c5b4185ed53ae33ab0617a9484b8c7338417a9406ba55e8e23452c2a9684)
    (by decide +kernel)

theorem part_2_0_139 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5ed42e464d00f0f7a137e1ec105d6f67084f6ab1ad9cb2905ed4badce7375135e713ae7dd385a35e25584c282c9d1f15cc4f6aad32e6b6b3031498a17b04ea5738417b156f97e45dd079804d24f6a953a601028cc9a02f73583b55d2c66508f68958cda5facd2032a07582f609d3c8fbb460800bf2c60513d8a0ca5845e5708afa817b14eb2bf26e66bace80599cb3880bda975b9cef00be2f600d59841a0b55c9409cd38e5385a7361bdd24d185560d100b27bb365c904f6a924d8ba3fa42d6985ed1bad0)
    (by decide +kernel)

end CompactNopert231

end
