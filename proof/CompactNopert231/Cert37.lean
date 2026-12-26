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

theorem part_0_0_134 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f0bfaade9ac814684063451349ccd7a0a315b46fc4b012724bb0566e36944e9ff222e1e36789f98b9ca0d1cec4d47914ded44aa98c5257ae18e657b44177eb8170db30ab87ca712d2d240bdac7427b9927581eb392a966d13b036e34ba1b9469ca27777ee59c8cc62956cca2757b5d683451866d2ba82614168e48a665e29b5217753eb509511abb9d3f88f58337b532bfd9b639607ab654b36a5da2d976818fa05d729171b4a175c402610168f06989d4b01746ad162ed79c2ee322616269c617540799033424d4edbd12b5e72865e60549ab2aaee27a9d9469c294bb194013080b46ee2e33485585d3df99c7e770a5ea51bda90cae487451d45482af9a2e4918556b918555c95b13754cca16a684e5f15d5e4930b523774af920cdaa9be717a4294e993802610168f170df46a05ed5603934fe3bc850e0b05ed4ba20e2ae88afe0817b54ec61f57c20bdaa74a83d8eda1a5c21ded0b50746c7f0e9a86421c58cc17b52d4bfd65004c202d1a)
    (by decide +kernel)

theorem part_0_0_135 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661eb778f683630ad23778cfa1aa052134d32185def3e50c58ef1ae617ad2ec4b74547b185ab4ba62517248c2ad0488d2a479c309ed2c52356171d248c4a9a920b74912302befb1ca615a558a714882aa704098cc3c5b15419b7060d2a7ceab8b521960a1eb5f3d42d5ab1bd2d82e77d7f250b527775985a712a51998876107490f1689efeb9b7a2c985609dea1c70d1d756c569386d823)
    (by decide +kernel)

theorem part_0_0_136 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26330f35649048c44fae7334aae2d48a5f0232e985c9d00480e75a92e4dcdc3c71149e2d486511a5917cee626ad4ec6d205c35b42af2df41cb5c30ec0cd0a16ac6f3cb1825d98b7b9b33c5a975ae2de3218c515a9d8aa8a091f9dc6b576a8095916a758b58b51c5a886d9acd02a6d92ceecd334416ad5884)
    (by decide +kernel)

end CompactNopert231

end
