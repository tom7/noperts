module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 24 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 18432, 8192, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x49ee8d8c836a55b4cf035983e8cabac39a4ae896e348cdce93c569d987be3ac99946e8b046935e6a27bb70cfab17b8017d6efc0091d2229f349432ed41ab9852354e10b61b49295435487357107557dac9bfdd1bcb7d4d165c5c5a7a4a30ca909a33e400c139362f16bf4966f4bb026d133344f2bdf9bd21558d0b0ddbb82c998d5886c30a1e356d3200518150f1aabc0612883543c790023facc9985571e7cf825548c2ac00dc886936812ebe7642c4b5f111d3328dd115799a44669bd230bae21e7727da9470c8c6e17a46ea73344526928d58a00615dd2ea2e9946d982f1a8cf206f4a032b959ea4c9b8a23d030bafa50d6cc291abc64e2c676e267cfecb0b606bead037b901964d5427af03954aaf40c2ef7488a43c733fa3263a2a30dea40655da44c9a362999a85e81bb17146a39854d902f50ddcb16fa35f39209480bb177abb62d23821e0772a6564e92d3be4f61ea40c20b626617153d7c18e70553c41772ad4302e31c0c12a5a6dde74dcc37b14105b5b4beca9ab776a89ea03a53)
    (by decide +kernel)

theorem part_0_0_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 18432, 20480, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2cd5d9cf3b62816a86e975fc4a18557c51ace92fb741b5417435a15f9b55a30ab3062cf223725d10593cb5b350bdaa18adadb5d04a1092ed5f6f56a8620cb1c)
    (by decide +kernel)

theorem part_0_0_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d4e9d856cc2d50ddc6167a7cb31b4e17029b4)
    (by decide +kernel)

theorem part_0_0_99 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30c5d7ef674c8f6942ec26d3b185ec549adfa098a6d550814c2caec290af685dcd2788ad3aaa45b34df20bda776b2de20b4eaa61e48ff40b327c0a060f57cb4e27b5859515f958c4f62af694c9ee33e8826a46ee96593deaeb106c485d28037f92b856a857b44ec59fc4d78957aa48f86269d55004c382d1e95cd9539dc5f53c5a176d34698d82e1e91a2e57c182d62cf2e315b2a2f985a93bb8b302e2556cc130692b99dc85a93ba50098705a3)
    (by decide +kernel)

theorem part_0_0_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x121f0f42764bd773c50327a5c72be85b563ae13823e290b9e6d8c2541b152ed1131785d64fa240a9850bd53033c664ce2f0ca6388130f87a6e49918f97408a4cf131acb69a8c734c461767e18b0d315aaa388c261f0f31ef8157483d033595ceb6c95d11026956325cb09826b54a7e2204d2ac66db5cc6f2604fb0cb8980eb93493e10b69173501d8386148080e2792c0aad9e85b48b88150627792f794d2c12642e0a0536f90d88cd6524ad594f46b8955229edb53c549837f2a0cb8f282715a476b3f5444671ae2903a6350d0315a55384862d5938cd6675175fa499c554675dc46734ce237546e204c3e1e383d5683438ad2675fff904c712aaa0b8696f5b9cb9a922b49c72c711a)
    (by decide +kernel)

end CompactNopert231

end
