module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 37 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_130 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7c2feab7a6b2051a1018d144d27335e828c56d1bf12c049c92ec159b8da513a7fc88b878d9e27e62e7283473b1351e4537b512aa631495eb863995ed105dfae05c36cc2ae1f29c4b4b4902f6b1d09ee649d607ace4aa59b44edc90a5510fb904b40096dded9cb753152bb5432d9b8e515bed75a0d14619b4aea098505a38d99df85895649b1217753eb509511abb9d3f88f58337b532bfd9b639607ab654b36a5da2d976818fa05d729171b4a175c402610168f06989d4b01746ad162ed79c2ed92669d23bda17540799033424d4edbd12b5e7286599e748ad5aaee27a9d9469c294bb194013080b46ee2e33485585d3df99c7e770a5ea51bda90cae487451d45482ac8a76417a556b918555c95b13754cca16a684e5f15d5e4930b523774af920cdaa9be717a4294e993802610168f170df46a05ed5603934fe3bc850e0b05ed4ba20e2ae88afe0817b54ec61f57c20bdaa74a83d8eda1a5c21ded0b50746c7f0e9a86421c58cc17b52d4bfd65004c202d1a)
    (by decide +kernel)

theorem part_0_0_131 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661eb778f683630ad23778cfa1aa052134d32185def3e50c58ef1ae617ad2ec4b74547b185ab4ba62517248c2ada2149a5467a9f982535c52376119404e832a8968c2e9a920b74912302befb1ca615a55e9214ac2aa704098cc3c5b15419b7060d2a7ceab8b521960a1eb5f3d42d5ab1bd2d82e77d7f250b5277759c5a70aa51998876107490f1689efeb9b7a2c985609dea1c70d1d756c569386d823)
    (by decide +kernel)

theorem part_0_0_132 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e7ec98680936c52775eb3b23c5aaa8d2c8be7731356a7636902e1ada15796fa0e5ae1876066850b56379e58c12ecc5bdcd99e2d4baf746d46a88958bb8c733c5aaa86d9acd02a6d92ceecd334416ad5884)
    (by decide +kernel)

theorem part_0_0_133 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 8192, 16384, 8192, 12288, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26330f2fd7e44a83825597745cf040fa482d2375cceeb1a594705ade9704f24f129c01a4361c6ad45931d9bd332383140961c6e9ae4a28826286eb0aaea7d19892284103b2a376ac81e8662c6ae29417a351b16313ad4eba81572a3824e3770c4c01d32548c51c6ef462e5e262c6275424d5ca90b86c8ac6efaa67c98569562)
    (by decide +kernel)

end CompactNopert231

end
