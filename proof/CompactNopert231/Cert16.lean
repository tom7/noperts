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

theorem part_0_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 16384, 8192, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcca41d267708a90c0efdb16e1092521502972bc9cd5fa0c4d72d765490304a9ecd9224b5435636a7f5869ada50e92d4018f4180496a1cad3c1f10f7c45a176466ab2e3194baf7755f81ca0b482d7deb999d0704aad985b975aa39636bc60c96975b7a37a7920a5754ca9bcac55ca09182d67706345d59a2e0303ada)
    (by decide +kernel)

theorem part_0_0_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c461e014b715d1da2614125a5d35b9de92271f7953288dd22eeeb4e4e5226505ba9c)
    (by decide +kernel)

theorem part_0_0_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_0_0_75 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2000048cf5c2a374e16e2db4ef8a17171832e496ef8853edc537e0b0187e0c7b0240c088bdcb286d70ceebd75a4af02b9450bb022f8e84b8b76f517cd0317acc5aa00f947013080b44de6c8b17ab72b4ed38e617b92ec3add65b291b3db744c9e50ca5d4b6cdc61bd57c19f2485d39b99905e9563e147ab93272da162f495d01d9c4c5edb2262f03b9adf945e9553a72aa97cb30cd4577373520bd2ab89c04c202d1dd4afd9c56656be1358e2b2aa6055228d7122408da004cfac7d6a858ad2d8a5f18e026101698bab98d5b163678d88ee75a5440f7d0ed031719ad25971558e8d338ab9c09d6893388dd2f061f80f662b9a496795338ac32d0e2913e938658a998c2eb8e02610168d3936339962f56055bc1e6208a34dc694b17a432a803956d4d42dfb78cadec60c5ea2cb0b9a1164954c70130e0b474437c3e482fe477a654cde50cb8ec619f1fa949a4807601dd99e860d1b504d4876057a1d9651ecd1350c32c30246e4ec1030e9c9fea89a8619208fa406b103afaea66a998c2ec308a26354a70221b806f04d6d1d9bb92c99c5e1964e5c1368660819c52eaa0967834cc2ac17881588988d56d38098705a38169c78aa32c56976173c22c54a99b98d78ac77838ad490c9007d1c04c382d3504d98d3302b37ce288a49181d503eb623a58e44c461764048c4a96e0261c168d1)
    (by decide +kernel)

end CompactNopert231

end
