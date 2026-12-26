module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 190 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_150 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbb5ed2dc1960f54dc0b16ace6941f96585cb15e8020655927c52f576f2458e00593271925b15a8e60eac6e7d20c315aadaa15b4aa369bd52629c52899d0349b6590514aa91cfb4e8271ed6f18c5ccd385d29392f3ad0618a4ceb9328af3864502e519d2e39e60331721a6a59e1e639b5e2b31432b9699409f35f647ec5a2b399d3cb2f73d0d16ab106424275d4c10526a5d7aca8970f9e785532889d0bccc45b4fcb44c9a27575afd6e4fd51c4d4ab3f194737455b4556a44175c64869d8e85f9764980e74fb070c5aa4caddd5b0d1ceaa0de0516f02ad37cd1935262daec7deea62e5804f1c1009c4c5eb1f9042e22d498a2b4324dc325b512313771d1bee0b96516a653de25e870ada814b16a5d6422e74000ccae19abd88932c60b69934aea0d0cf3f335628a98bc2eb908f0acfb8fca960a58bd4ea52e2f34fb4ee7aa9071a34b193dc92db19ba9cebb3eac19651726551a03971cddc700dfa660168ad36541c136c45aa49856b316e243c81896bd60b96a7636f9a)
    (by decide +kernel)

theorem part_2_0_151 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5e0d2ceae03a9add870585d73eb8642b47245ab3ba7714f3e5aae45c607744d29eccb11ab0aad645aaa4423ec8e03e70fee5868c1835693db10db872decd48aceac4f0fbaaee6e616ad2eb20b57aedcd2e8a172c4ea166e26a816ad58d80f9f8c2d5aa88)
    (by decide +kernel)

theorem part_2_0_152 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_153 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_154 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x8a784bc9cdf9dcca61006e4a94ce3912e1d7689c42e2d31020d7d22ee0e2b2ab09e9e59f20d71285d4c184f34ee7b994bd57866cb7342095437a7e745b82aa23ab1bc1d25a2da50ba7315e5ea8300e46ad54eee4635b0188d5aa4a45fa476a9c5ab2bb1b0fba4172d49ab8e847dc7af79a9bfa65d3d0fabc7a16f5297071432b4ddcef1945330dc32339f7e1ae2eae8627c435dd0b8c1c520752d0169a6832c56ab077d9c1e7749b40b56603066f516561be50adbd578f93dbcb1817ac9594e2b5141aca827b2b0f9dc1ae902c96a49654e0130c620b7a5171285a94633b0fd627241a396a5bbba9b2c4a4067251654c2bf05e09dc7e69a0bed754335a925b4c59433774a456555c8b3df5797cd557cca175bac9459d513d1136757018b394572b5a19ed660c6f792c2059c5450ca18eab26528f45c925721db3504)
    (by decide +kernel)

end CompactNopert231

end
