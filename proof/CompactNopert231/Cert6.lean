module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 6 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x14e3760e534aa8706999a1ed277010a99eb518ee19ad2e9636df9e4b348ccd020046200089622d83a4ce4b0ca499c77418e69554632c74f122088eab5accae3400cb8aedd84847f9419ad2805a5c20eed48b7b502f50dd862533686ceda1000dcc34a4a5d1099c86195b867250c2ac6dd6b58a49a35f391e0f9792b37f0b8a461951db6b3414e350315a5d55ed0ae82c6d2e8b1b4e958c2ecee581ea6651a40ab280dcdb7f6ca18558e9add06ff618f16944d87cb17050b8246195390fc1c47c8ae6592c17ad2ec67ace2e85d0df256cde0305ec58e56f3c6230b56aa7038f59a00dd82a11b91d32181d7ba93eadc85202291baecd0caee48ad2ab00c371731eb6c7356e7bd891bf514cae2910658e505d34f40bd2afaad6b9856955c4e02610169618c6b6017461579ee7e7b3967d038314195bf358f166a6c0ed9aa06eb51c1ab486d4fb8fc8678b5571bb5d15618f40b56a7639bd56ad2be4d33580ea6b2e0d18657aba6b9b0adb314706add0f5f21bc2daf45c5a2755d8bc4b68558f5be91e0d55a7013080b46470e026988d509f689313aaa225b248c2ae6528493855529f5d5a842dc9149c2e976ea478a5559dbd9056a571a0958d270aaa37013080b4726bb1f24e0b32546d76c56176fee323b44ab9b48482d3aa9c04c202d1a)
    (by decide +kernel)

theorem part_0_0_12 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x454c7440a985a91bb052484d5349a74482d49dd9fcf3b4416a4eea7a4964b082f6a5e92ba7936cd105a91bab19d0a8da30ab41a234b9cac24e693855be18852d189d339ee1a7154b41b5217661b5d2929ce8d185532157c6dcd2ce816b0eebd7364169d54c04c602d201a5d3591a8cf9db89e5016acef4091be88422709128d59c2e8098c05a3)
    (by decide +kernel)

theorem part_0_0_13 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xbf8f5531354add736416ad55018edfb4b0a991ed017cc0ab40e4e0e18bdab55d0b0bd1f8cd730641c878b44eefd0e29a826a9596d10cc2e86d59c2ea013180b4)
    (by decide +kernel)

theorem part_0_0_14 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
