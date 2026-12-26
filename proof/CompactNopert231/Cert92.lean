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

theorem part_0_0_435 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 24064, 24576, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x310d39a540bdaafad99187fbf1e4d7c325206f691dfe5a79e20cc5c957ea1082246f405d7feff1f94edbc1799b43beeaf4f6906ec2be6402694fe14167a061778db649969d29f62211c6f205ddb8d6216c879b5061cc4c36aefae1cc1ca1bd040cab175c421d5c967719c12a1a96396c2f20dd67aecc83bdadaf71e2c1ef017906e8d3019f57585ffa7f85f948d6a5638259b899a318b17d4a1da83ab46f6a081b627fd3f81f22d9fa6cb2d877caff7e7baa674f1ccc7b4830cacf63a6e1d8bfdbf1bcdd045a242dbc0d3541bbdac6643258ded41036c5038fa2efa98303e54c852ce9396df55972c16f69061958)
    (by decide +kernel)

theorem part_0_0_436 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24576, 16512, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x171a3c71663ae5d763d98d50d29af185d)
    (by decide +kernel)

theorem part_0_0_437 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20480, 23552, 24576, 16384, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6a1d7b02817b55)
    (by decide +kernel)

theorem part_0_0_438 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 22528, 24576, 16640, 16896, 16128, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x412dbb985ed561123cdc848f36f4f45241d42f22b11b5ee13c49510bdb45c5500d04d23762dab8dcd19c61cf6906196386509c0c9a582f22a60)
    (by decide +kernel)

theorem part_0_0_439 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 24576, 16896, 17408, 15360, 16384, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2cd5b9f167708f70c2ef6bc4f3861ecd0a17b46eb99246259e3ab76bc2a9)
    (by decide +kernel)

theorem part_0_0_440 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 17408, 18432, 12288, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b13133adb1640a36a82eecc3b156b4ad3cbd5c2ddc41b89aa1865711fb2ec949aedd5586d505d516d9654c1b6750c2a9db191a77662274c4c0a5405ee1bb6c2e14bd48fb3abda30bad71a2f0de102a73aa9679ab857a65329e20bbc2a36f6308df3ee0cca1bf30e27b541964163831c807ad52e0)
    (by decide +kernel)

theorem part_0_0_441 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 18432, 20480, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6084fe03c7d31d366551fb0dab5065821a67513a8235e20bb27344c4a968596aca7be4ab7a505aa3bba28b905a7563)
    (by decide +kernel)

theorem part_0_0_442 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d5d88356d46d02bcc6216ad56175e134e15a6db4)
    (by decide +kernel)

theorem part_0_0_443 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x733ac9a70ab9a8b105cb55d216337abdd51af385deace5b210ed0aa2019dd591d63442435d9ac651daf38832fc3134bdd1bda20bb14bc0ab2b3146bc4174fb86842c2c2cf68957674374eb5ae7c1053c2560bd71241b2d71c419628587a67cd81d9542f69dde8488936a30b4e274339ac9c931569c4ada2643b4d2a1674d1c544f1c34e256af235ac4134ea8115863cf525b4e1761ebe269c2ac976ea02bb0d1dc5755fc38ad2d9af38820b426b59d5e9ea4c2e395d93d104661a721dab03b3cd9ed702e4541b5c703b26d8992f103873669c8ac00a6eafff3af17035b2789e84f7d1285d1e0e69252abc101015d767828b1dab0bbc462b75baa5da8a1536554766e70d71cc1965cecd22de135a6cdb0395d99d1604715034eb03b609a098b05a4)
    (by decide +kernel)

theorem part_0_0_444 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x317652f105cc5bb04df2b5a1b440bda7761ef959cf59ea816ad57ab06d4616ad5c5670f66850b4eaa013180b405c7e636982ac5a0f43f1c08e2a68b56ea92e53269e35895ebd85545a70cb064e1ecd0ab72bb2c0ad89cc1950098c05a3)
    (by decide +kernel)

end CompactNopert231

end
