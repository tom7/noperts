module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 167 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 12288, 16384, 16384, 20480, 12288, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2eb711001a82dcab917182d889df3920066cc30ed2a6f6a4a1b5adde21b52abcf3ebbaab37ba94005b5da24003113aa9be5a66f28e57ba515fb59820da92ba8a607a56235880a730a076977a98957d72cde9186d3b2116d1f06a15e91ba5b4b0b426904e59a552938fe4a0813f00a402e7ee4a54aa0b37a472a3f57bae46abf005e974c0117c5b004a66f2865db69eec2f35a3d250bb0b9d354ccd28133345d90f7608f49554d4a3d8c916201be9dca6e61f5d3378c32feca75d713cd9554a8c02269185d310e3657540cd2a942dc6464aa5ae00bf34e9d1a17f19094cde51ca9e7cae5ca351e511c0038c4dfb77d3650ebe5dbd25186520ae06a0b5d4f658c17a44e914c65e16b39d4174c17a46e8d92eaa6dbb102f489d4e625b6306eab91a9189d7630582a06c16157c85bc266313a5323676a30bdcab138a3a2879502d48dd3eb9e2ed6c3f7a7ccd7882e9e5ad137e3e612d4b436a232385c21ed10656556f6ec40b63ab6af48c2ee1d45b8f7bc11e9185d468c7b67430bd2374a07c5f4343c4ab8aede5f2a16009cf5aaa1e9409d29c)
    (by decide +kernel)

theorem part_2_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 8192, 16384, 20480, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x313888a5aab106d485d633c882d1aa95e54c70815a30a512c609850592)
    (by decide +kernel)

theorem part_2_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x11c89e9edccaf68dd10ccc722a2f633d6ae9dc09ed2bb10729e32dcc6d289d69d57bc8235e255e7fc268c2ab8f0e28e657b9552e4eb86b3d8af6ab346f326946ab51c6d6b863134e57623c245932cdaaa8361592ba4e333fd84cd1c4d8d7c0395ee69c569b6200eb1812e54062bdc27685963d91c0753ddb38e41ba168b61a42b24ac99601c6d391d6a16826a7cf81c52c0a74a0335e720a55278e79e0cf2815af389d6b5c1e5cfaebcc11588f69dd1ebe2ba9cef0ae80c271c8e94dbb75eca356254809a699125bfd1041b4aab6aeec1b46256355b31376352cdca4cf197b942496c172d676e4f01c5274c57b9a41dad32ffb8239a55443625c8b36aae112d6b0469caaaeb8a1f952a2b0e4b64bcac03b5e518a531073d8ea3b356a35e713aa2fe1356155b152fa985a754ed1249e413daa981b599c19768774ce056bce30cac4)
    (by decide +kernel)

theorem part_2_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_65 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x474d23c52a85eaad618845131395d3cf5ab0576a935778dbc0972e030e2d49456bb33cd087d95bea7acaa64d38e512381ca36ca6bae6e1b9cfcf403c5ab38a5c75b3685149c4ea9b88e6dfa359ee89cbae8f617fc364918a579309b76741665d33677ea734ec88b52314a23daf99f79ee522d489d62e2d9b64585664f3e993b65af486c9220cb0c75521454a95b08a2955cc413aa88266c8aac682e16b5a219972762cf1264d2685d0fb6dc4bf6a16a5545f7882e32b07ba2cd205c95626398a395db115724a175ac3cbf186295446e0c6d5ca105a9553976b9412b24f2cb82decd78e2ed49c4195369a8cd35b67a25a313ac39e8c616a571f6cd39)
    (by decide +kernel)

end CompactNopert231

end
