module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 48 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_174 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22016, 22528, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd09323cd804cffb5ff030a5d3d55289111b9405140d5a2e74ce3ce7b4820cbc591c40a80cff5fd9b173aba682f689d809bfddfe0c3cd23d43cd2ad84361b472fc73e2c7b4820cb1ed461c90d8db135246de9f9217904e9f58de6ecec4d0cded428c05e413a2030ff47f6296fed37962893600e9ec36d2bd45f1ed20832cb48ee67c8b85713c8aa7a126479beb0c11cb3d865087036069c85e413acaefbb57030b1410b219952f2f2082e8)
    (by decide +kernel)

theorem part_0_0_175 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 22016, 22528, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10206bf1c4a478554db7958f098506c999763ca354f20c2ef5d4b1865501be7e63b8202f20dd2cf8b4438af428980acef20c2e8ec999abe641b3942f209d89cb263d9b55b5a57906175d42a6f4b1285e455a270027e060154a7a117703d62ade4185d6f6a690593135e60cf20c2e8ea16eb4d95720de40bb05d97ecde20aad1)
    (by decide +kernel)

theorem part_0_0_176 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22016, 22272, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa854de9a350bc8ad42a6f4d1a85e456a1537a68d42f22acb431ffd1b89b79210336f907962a419759b1626fa1e9cf20c41956d4272ea1293a459adb2c9cc7a23c4174afedd68eb59d2f6ed73bc820bab79700c92afd7abc820ba46025c739d1c83acf47b89e40bb3b0f7edadcd6b7a7b09e40bad542a6f4b1285e4559f308e824cb1bf12919632168eade4105df5847739abba272389c44f242f209d3b4e4b715e5a36e7d82f209d8e5931ee26d5f3abc820bad17ce2bed91e40abb5054eec4ded5ad2ca920e96b47617904eb4c340bb422d6f4f679041760dcc5f6c8f10556a73577e38542f22b8022cf3bab3b474b13c0cb485e413a2ecbf66f10556886eb299476f3f70ab957790417632cf4c3b32ab79d967904175a)
    (by decide +kernel)

theorem part_0_0_177 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22272, 22528, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3a0cd20bc6ac35b649bc61574c1e79aadcac24bf72f47646509e40bbd27a909e155c5be6b212641b5eddae77904174fb2244e31a2d6f4f623c61744)
    (by decide +kernel)

theorem part_0_0_178 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22272, 22528, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x684991e6e611d6c6a372d82cbe292b91a4f585e413bd884a698681f6c6582f209d38a2886b8f6eae1592ce47882ece2908b0cfc350922d39a405e41ba2bc6d8fa2c2613c8aa6b3e3d6474c713b1f374c87904174e9871c94dcd8730266e1a19217904e8)
    (by decide +kernel)

theorem part_0_0_179 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 22272, 22528, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x89abdbc95159e40aa7ed0b002096613134750879061778b4fe2b6368d71520675c690bc8374fa9db6a3b4cd2c532fb91e30ba0eedc155b57e2c579061762ec69236b7316d568c37902ebab0b46769b8d70bc8aacdf4559c05128258f98be631fd5bc830bac75551aaea1fc2999e4185d1c4bcb6d6e6226e7982f209d9e8cfb774e7389285e413ad1)
    (by decide +kernel)

end CompactNopert231

end
