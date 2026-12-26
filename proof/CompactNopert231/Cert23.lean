module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 23 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc31337a1b9aa0daa0bb8cd8e82b0616a46e9b34ed55102d1a5167dad0f7463685405318dc0dbd4933185d47bf89230aae48ee70d6eb81c83cc5d796a17e6291ca0c0da941436e4161b14eac910f185d3e4ed2b6d5e4f7b3a4d578bf7d861bda9406de4b326386d24d776d6dcb61b5280ca1d8c154c2eded3840f3a85ed50e5c68e5323830bd4375b8c44c4f4373644cc6175fdd2257e7c769dbb75c73485d75e7c07ed54cc2aaf65d086942b29db8cf0d9b054954199d6f789850a92a869d73789850cd2a87ca62b767a7e8e7ae377a46175b5e1e44dfacdd230aa5c2aa3d5b476c148d56b9ca3ce5fbc58a7b3052313af736f51ba54413d21740af9cc2faaad62a91882eea4829342f59bcbcc56c910556a39356e288a181575af4d11da3a4d2a5e51bb9556fe7a0de854f9f0941a1e3568a64080a98dab67ac55e818412978d6aa96edbc0b8c644bbaded4e61bd48082db62b7753b303d4374d45986fe1a993a6253369aed1b7c01ea18a56e2a9b620cd62d37142e40ddb8c94646f59c37a8c714d61b9a20cb92e8ecab35e5135e7ca37b901941b6c927c80d9d39a2c3d6461bda20cb1bcdcceb6930eb0beab652ab5ea18836b78a51e8627a15a4d4d4c82f25d580c5e37713a1309ed40c36992f6d669e696e1ab6b57b0620cb21b988df8e576aa584f629d6d04c302d22)
    (by decide +kernel)

theorem part_0_0_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b6e0659b9b234620b8307c2bcf746d10554fa3c338bf0b348256db253ae7059559ebaa12184f6b092a413100b4)
    (by decide +kernel)

theorem part_0_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 18432, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x87662c343c6af8913634b35d9aa355abfe0a37b9020dafd1147b057d25cefd49de663157d6e9c6f72081b719a9d9f6cc6f711d9cab7b2627a155956a19705e24392182f68dddca4cfe8aac81f707576260bda314b34b4468f7564827a00ea6729690a71c9a5bd926d21d601c2f50c52fd015f6c8278155d4050cc205e2565d8aec594c430c4b736413dac506db183a0adac5849aceb513d8a0ca1b)
    (by decide +kernel)

end CompactNopert231

end
