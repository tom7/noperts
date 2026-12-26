module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 92 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_436 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 17408, 18432, 12288, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b13133adb1640a36a82eecc3b156b4ad3cbd5c2ddc41b89aa1865711fb2ec949aedd5586d505d516d9654c1b6750c2a9a9bf45e9742a9523a347cbef5b477138912b6893ae2a8b89f6bc830cb6c2e14bd48fb3abda30bad71a2f0de102a73aa9679ab857a65329e20bbc2a36f6308df3ee0cca1bf30e27b541964163831c807ad52e0)
    (by decide +kernel)

theorem part_0_0_437 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 18432, 20480, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6084fe03c7d31d366551fb0dab5065821a67513a8235e20bb27344c4a968596aca7be4ab7a505aa3bba28b905a7563)
    (by decide +kernel)

theorem part_0_0_438 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d5d88356d46d02bcc6216ad56175e134e15a79b4)
    (by decide +kernel)

theorem part_0_0_439 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcdb9882d3ab4e4cf31d06b69c0eba42c66f57baa35e70bbd59cb6421da1544033bab23ac688486bb358ca3b5e71065f862697ba37b44176297815656628d7882e9f70d08585859ed12aece86e9d6b5cf820a784ac17ae248365ae38832c50b0f4cf9b03b2a85ed3bbd091126d46169c4e86735939262ad3895b44c8769a542ce9a38a89e3869c4ad6e84cb4da89a75408ac31e7a92da70bb0f5f134e1564bb75015d868ee2baafe1c5696cd79c4105a135aacf20e62a071d593d104661a721dab03b3cd9ed702e4541b5c703b26d8992f103873669c8ac00a6eafff3af17035b2789e84f7d1285d1e0e69252abc101015d767828b1dab0bbc462b75baa5da8a1536554766e70d71cc1965cecd22de13966cdb0395d99d1604715034eb03b609a098b05a4)
    (by decide +kernel)

theorem part_0_0_440 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4eccc9ab0ab04df2b5a1b440bda7761ef959cf59ea816ad57ab06d4616ad5c5670f66850b4eaa013180b405c7e636982ac5a0f43f1c08e2a68b56ea92e53269e35895ebd85545a70cb064e1ecd0ab72bb2c0ad89cc1950098c05a3)
    (by decide +kernel)

theorem part_0_0_441 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3459720b56ad4bdc4ccdab5615562dd61a96b99dcad7982d8331a091728aceab9c4e2169d5d1eae0905318a942f689d5fd92816a05ab55d33c179c1e74c14d013d4d2d2ad381284be7d597733c1ea94f3cc8d9764bf3676e6c51340015269001ed97172be5329fce565cc22f6ace50fae271d855f6f7d1fe48f17b332f13f83c5aa0cae2b9a92aeee2d471af2670dce9f078b561900017a3d96de0432529db87572b31e0d50659d757bd08b0db4d685ed534b73beb1713dac506dfb43134d8a3d596db4a0af625405b556389ecb8c1a715adbcad95c7cc3079dda39b0465d6a235e7038197265dcab8c29abd39b007f766ee306536d9f1834e516ae20130e0b4)
    (by decide +kernel)

theorem part_0_0_442 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_0_0_443 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6d51540ec6d3944ef8a5a4269154d62ebfc9a7105c1d6dd78a14c72b2c4c01a2506bfcd37c3151209ed504cf92613100b4)
    (by decide +kernel)

theorem part_0_0_444 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 16384, 20480, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7bc5a30aa76c9f392344155e6a6a436915c9cbc75ab6f4bd5af105d7c821f49a09a155e82ce4a55b3f4ac3c73235aeb4e71cc89ed4125eae3e885f46bb37413da80cad6d6316d4816e6fd9613da175a)
    (by decide +kernel)

end CompactNopert231

end
