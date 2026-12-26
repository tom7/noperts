module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 22 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 16384, 20480, 8192, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d7b4f648a185536a3f9350c2a9cd37482a1abda44c8f3a62d8285ea1bb6cb4eccda617a86e9ed186bca21434d42f40ddb4a4655253d4bd2861024cafadd8c9a9880259046843b4806424ad0877e1f13d48186da96256720503c6a932f3a0d8f16e535655aed52c85ea13afa9341bb4ee08278c2eca96b5ed95335a2b68667c4a6713d480cb66aecd5a5ba403d4274b5dc518edbaa14895a39b9fc906a42b5b49dafc705fca8dea03a4050f542069ee34af119e4185de937882f1aadebad255c56bdf579061761df5f13dae791f51d5dea105d6a4c72d0c2fb2c2c3d7d5ab329e20825ea94aea5679fadf66185760bd4314b51b2f28b31adbf01ed7aacf5082097359a0e101ea13a14711203cdb76483b2675673927680b0ce713d4104bd270deca8adebc1562a27a820965b2eb2032981ea13a66b96b51b2f3eedc301ea13b03e6a8ec70516aa9e203a07664c4ba0392baa07882ee49471bef16f8aa07a84e89d6b46e6427542284076cd6d9af85f6827a80ec0a1ca118c0f5ab1bcf412aa4af5b98d8aa7b040953236b5f9ca284055a)
    (by decide +kernel)

theorem part_0_0_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 20480, 24576, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xebf0a2d68a6d1aa4e30bb830a0aada5fab2b5470bbcbb05ecaecbb19cc56a16a4e3944)
    (by decide +kernel)

theorem part_0_0_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x419782f50e351af585d81b186290e7a05ed3babd520fa0d856cc2d5a8f2b50c963795a5b7d42f6a5d8024af95865c31c618f5c00e2c2ae34448698d17a02f6ad493eada3d792162f6817b46ec1238417a953004c602d2366618b84a0878b42ec37ad830e48b49058ea9e2d4865130e8faccc58cdba694e961c2ed643434559aa2b13a60d99b997e57914de75bc9a55c5a9386d9e670373b24c5a70ca50098c05a3)
    (by decide +kernel)

theorem part_0_0_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d536332116e894a2ef3958f16a832bcbc0fe23c5a17042e929448cab73645344177d14e1896e2a826a82ed931f2d2fdcca8f4d1a89ac502550575ea4da20a83b7df284bc716894046cefd812c2d27a5daf12806a728aa1fd508e4c2d49ddf125482d3ab1c5da44da5068cb0b5cf6195118812ae2b6b32bccd147105d7c5c6631314aa82bef306d10559740aca76f1e4884c26a82e8865f36ca3caf0d18463d7b246771bc913dac54aa20130e0b4)
    (by decide +kernel)

theorem part_0_0_92 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
