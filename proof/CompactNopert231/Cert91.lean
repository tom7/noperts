module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 91 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_425 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19776, 23680, 23808, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x55e3bb45b33c52f391c4606f685dba0c9c6cd50bdaad122d8a63b68b5007a43a02f68ddc60d5b68950bdaaddc00735a742cceb9cc7206f205d25fe5c2c774389c74f93c3c830ba94728bb56e4f11dbbba97f17a9e4185d2fdf7009dec6b52bc830bad083d3dbd93159e40aa91b2fbb26d2f01da3b798f18a9e4185d406c1d2d376ba9d73a8ec3c830bbea0114c8e8e6e74722e478c2e83c216fee4f50ceb3d1ee478c2ec59d00251c6f48e3a28320823c61759c84967cd27c85cf765f084a42f20dd8fdf7009dec6b52bc830bad0840c041e9ed82f22b8c1ab6d12a17b5586c9dc7b8d8677902a99fd138ec539ce4b974848f2f20c2eeb1f0516870ee6c661bc81762599e4b97b15dcd8ccf20c2eb1a41cb4c8aa17b55f830008a6618731720729a4a921b23c617492bf8374b4b80de37f58caf2f20c2ea7e640303936bacf47bbc830bac1c06d7570b4dce92e0695c9baddd308c40de40ba22d70b6053e19f6d788970bc837597f5a7ef87c304853ca3673356e7a78f28832763a9aac8d22f7b4830cb1fbef013bd8d6a57906175a)
    (by decide +kernel)

theorem part_0_0_426 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19776, 23552, 23808, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xbda8f80f623d91119ed185d)
    (by decide +kernel)

theorem part_0_0_427 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19776, 23808, 24064, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x331a5ca0136e9c2e1ab8c1ab6d12a17b55c60d5b68950bdaac22479bb879ac0a05ed57d9e35cc6d22bc562b760079ccc05c356e83271b3542f6aba62edb7a0da85781c85ad9b860bdcaa46cc0ed5be3c8770eea5f45da7906177a0cd20bc6ab1ed8be5579db09a456218a4e946178d567d9e31cc4d42b104750a134c2f1aac9f678c731350ac)
    (by decide +kernel)

theorem part_0_0_428 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19776, 19840, 23552, 24064, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5b77ff899c4b5e33f417b55)
    (by decide +kernel)

theorem part_0_0_429 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 23552, 24064, 16384, 16448, 16320, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x621a734a817b55)
    (by decide +kernel)

theorem part_0_0_430 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24064, 16448, 16512, 16320, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3b69c20b46ac22479b324e92f480aff1fbb5bb8737a82f691d81c5fc77e8649edbcf1701bd15ebafa5dc0988e306d7b4830caf88468fb130ae47855220)
    (by decide +kernel)

theorem part_0_0_431 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 24064, 24576, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x310d39a540bdaafad99187fbf1e4d7c325206f691dfe5a79e20cc5c957ea1082246f405d7feff1f94edbc1799b43beeaf4f6906ec2be6402694fe14167a061778db649969d29f62211c6f205ddb8d6216c879b5061cc4c36aefae1cc1ca1bd040cab175c421d5c967719c12a1a96396c2f20dd67aecc83bdadaf71e2c1ef017906e8d3019f57585ffa7f85f948d6a5638259b899a318b17d4a1da83ab46f6a081b627fd3f81f22d9fa6cb2d877caff7e7baa674f1ccc7b4830cacf63a6e1d8bfdbf1bcdd045a242dbc0d3541bbdac6643258ded41036c4ffef38d6c6010de01429ca9d5a6c7f9934b76f69061958)
    (by decide +kernel)

theorem part_0_0_432 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24576, 16512, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30a131a55f211ce8a45c6f685d)
    (by decide +kernel)

theorem part_0_0_433 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20480, 23552, 24576, 16384, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6a1d7b02817b55)
    (by decide +kernel)

theorem part_0_0_434 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 22528, 24576, 16640, 16896, 16128, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x412dbb985ed561123cdc848f36f4f45241d42f22b11b5ee13c49510bdb45c5500d04d23762dab8dcd19c61cf6906196386509c0c9a582f22a60)
    (by decide +kernel)

theorem part_0_0_435 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 24576, 16896, 17408, 15360, 16384, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x585d8eb63b76cca47b42ef6bc4f3861ecd0a17b46eb99246259e3ab76bc2a9)
    (by decide +kernel)

end CompactNopert231

end
