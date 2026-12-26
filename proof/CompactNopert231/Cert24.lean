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

theorem part_0_0_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 18432, 8192, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x93dd1b1906d4ab699e06b307d19575873495d12dc6919b9d278ad3b30f7c7593328dd1608d26bcd44f76e19f562f7002faddf80123a4453e692865da835730a46a91b921a4d2e6ae20eaafb5937fba3796fa9a2cb8b8b4f4946195213467c80182726c5e2d7e92cde97604da266689e57bf37a42ab1a161bb77059331ab10b046937adb278c692aaf1e4008feb3266155c79f3e0955230ab0037221a4da04baf9d90b12d7c4474cca374455e669119a6f48c2eb8879dc9f6a51c3231b85e91ba9ccd1149a4a356280185774ba8ba651b660bc6a33c81bd280cae567a9326e288f40c2eb88dc521e636c78968b77a061762a1d31979bb6657a06175cd5427af03954aaf40c2ef7488a43c733fa3263a2a30dea40655da44c9a362999a85e81bb17146a39854d902f50ddcb16fa35f39209480bb177abb62d23821e0772a6564e92d3be4f61ea40c20b626617153d7c18e70553c41772ad4302e31c0c12a5a6dde74dcc37b14105b5b4beca9ab776a89ea03a53)
    (by decide +kernel)

theorem part_0_0_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 18432, 20480, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2cd5d9cf3b62816a86ee69ba4150d57c51ace92fb741b5417435a15f9b55a30ab3062cf223725d10593cb5b350bdaa18adadb5d04a1092ed5f6f56a8620cb1c)
    (by decide +kernel)

theorem part_0_0_99 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d4e9d856cc2d50ddc6167a7cb31b4e17029b4)
    (by decide +kernel)

theorem part_0_0_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30c5d7ef674c8f6942ed6df44f685526b7e82629b55420530b2bb0a42bda177349e22b4eaa916cd37c82f69ddacb7882d3aa987923fd02cc9f028183d5f2d389ed61654356882f6aaf694c9ee33e8826a46edd6c93dacdb106d485d28037f92b856a857b44ec7dea4d389562dedf86d38955004c382d1e95cd9539dc5f53c5a176d34698d82e1e91a2e57c182d62cf2e315b2a2f985a93bb8b302e2556cc130692b99dc85a93ba50098705a3)
    (by decide +kernel)

theorem part_0_0_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261f0f42764bd773c50327a5c72be85b563ae13823e290b9e6d8c2541b152ed1131785d64fa240a9850bd53033c664ce2f0ca6388130f87a6e49918f97408a4cf1318bc81530c92acfc3161a62b55471184c3e1e63df02ae907a066b2b9d6d8b725ee106714bb21640799f3d0a203cd8cdb6b98de4c09f61971301d8223e281f827b166b501d659a70304d6a88386148080e2792c0aad9e85b48b88150627792f794d2c12642e0a0536f90d88cd6524afee2b8995229edb53c549837f2a0cb8f282715a476b3f5444671ae2903a6350d0315a55384862d5938cd6675175fa499c554675dc46734ce237546e204c3e1e383d5683438ad267633a0eccd13aaa0b8696f5b9cb9a922b49c72c711a)
    (by decide +kernel)

end CompactNopert231

end
