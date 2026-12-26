module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 16 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨14336, 16384, 24576, 32768, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcbe08151aeeb3017034b290154bb1f109c0385e0f68fb9a032521deba08151bc08546a9000af55b72dadbe494db589c95f619a90efbc18546c000ea94611290b8366afbb1148531f1a19a90e890314d0e3302583f1c4a89a86195bc18df38687ba3f22083a60865b1e93a6e7094ae2272506580069499c6d878988be625e98938003a7cec51b79a713b44e4a186d6a9da3d4c6a42ac8)
    (by decide +kernel)

theorem part_0_0_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 14336, 16384, 12288, 16384, 17408, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2dd2fa90fbad032521d5e488201bc87d306b003eb9e0ef61cc53a44e4a0cb02f1b693735454c20760f5b4cd5342b0125f90ed738da95873521d29b5ddf13c62e514d1dc9d1c7207cbaa7b1e81c948082d6718df15cb8c0a40dd64526db93ece9c46dada5364aa4303a153e7e9f6a1b1aff957885486076ac0e4934360daabf6f25b60a6ca90c0eb09b54b58a2138caaa480bac74f4d82fe341c94875b34b0db3c8adf1a55ef9db2a72406562ea3fb812dfcc76c19290ec5eb963f717f2f9a5b53bc0e4a43ae708413844286ab21c24c8d32b97dc608ca2a491ba557d928d321ab49bb16740cb7b33586b481d2c2)
    (by decide +kernel)

theorem part_0_0_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 16384, 8192, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcca41d267708a90c0efdb16e1092521502972bc9cd5fa0c4d72d765490304a179692a40543516ba3b167579673238060a470496a1cad3c1f10f7c45a176466ab2e3194baf7755f81ca0b482d7deb999d0704aad985b975aa39636bc60c96975b7a37a7920a5754ca9bcac55ca09182d67706345d59a2e0303ada)
    (by decide +kernel)

theorem part_0_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26230f00a5b8ae8ed130a092d2e9adcef49138fbca99446e935bdd6329a6515ba9c)
    (by decide +kernel)

theorem part_0_0_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_0_0_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100002467ae151ba70b716da77c50b8b8c19724b77c429f6e29bf0580c3f063d812060445ee59436b86775ebad257815ca285d8117c7425c5bb7a8be6818bd662d5007ca38098405a26f36458bd5b95a769c730bdc9761d6eb2d948d9edba264f28652ea5b66e30deabe0cf9242e98d5d08334ab1f0a3d5c99396d0b17a4ae80ece262f6d9131781dcd6fca2f4aa9d39554be59866a2bb9b9a905e955c4e02610168eea57ece2b32b3eed70715955302a9146b8912046d00267d63eb542c5696c52f8c7013080b4c5d5cc6ad8b1b3c6c4773ad2a207be876818b8cd692cb8aac74699c55ce04eb4499c46e97830fc07b315cd24b3ca99c56196871489f49c32c54cc6175c7013080b469c9b19ccb17ab08cfbe8ec6f9142ea803956d4d42dfb78cadec60c5ea2cb0b9a1164954c70110e0b48978cc39a4aae3b1867c7ea5269201dae1ebb5926902b13491ac933185d8617b620cd2aa7044550dc372d5557c6a19bd4994022416920443700de09ada3b377259338bc32c9cb826d0cc10338a5d5412cf069985582f102b11311aada70130e0b4702d38f154658ad2ec0a9a62699b98d78ac77838ad490c9007d1c04c382d3504d98d3302b37ce288a49181d503eb623a58e44c461764048c4a96e0261c168d1)
    (by decide +kernel)

end CompactNopert231

end
