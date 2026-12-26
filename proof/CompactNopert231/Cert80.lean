module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 80 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_357 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22592, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18885e6bfbd7ce48f2055a32819ca76346d12d0b0bdaad6ac4267ea6c40043ffe3ffcbe4744b4c2513ec0c36841adf89ed20652b738f589376c5a88335c534429e4185db80d0615bcaee5c73e8590644f205d21c)
    (by decide +kernel)

theorem part_0_0_358 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22592, 22656, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa30877bd06807003a37927d4833b0bda277a0cd20bc6ac011ff6ff35e7edcab447586425031a1980f9fc63da41865fc00052bddc56cf4ca9fc05e41ba20)
    (by decide +kernel)

theorem part_0_0_359 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22592, 22656, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x759306c5187bd796bc01d1133388063da20bb9091e6a9d18b00007b7bf1a088fc884c412f1ed105d54f8bb2f5fa663cfa77790617718341086bede9b5cca3a4691bc81760547c2ec5d5f5318d9ea743c830bbc7149418f9da6b6ecb3281bc8176077861d5920de455642479bba0ea5d274d84b8dd57d2ec91e30bb9c16877351784ecad37b26c85e41bb849d28d36d64cc4b9b8f21485e41ba430ead522b44e35dcce3bc830ba151f1bb9717d4d636769b0f20c2eceba561bca6e2b0d980742a058ffb1bc81743bc30eac906f22a88)
    (by decide +kernel)

theorem part_0_0_360 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22592, 22624, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3110bcd6d55986648df87cb60ddce144490d63c830bb22d3c4007368b911de9762e91bc8174caf1660e2653e30e6319e69c53c830bbd747f316892ecf6e1ce314f32716478c2e8397b418d8df536c8995e45a3d4f20c2ea93ba2dacfbb186e0ddabccbaa79061741f588559947c19d44b5ab98a42f20dd8b7e4588228e2233b114387906175afad5dd51b4b42667328d91646f205d44de5a99fa5725a63455a677a49e1e3c830bb0eabe683c5294510b42f76c85e41ba9d2fc35e38cc09b1b69b3932e9e4185d458e66fa66989afd2950749d40d3c830ba177ddab803d0d02194bba4d979061766d492c30dc58d30b9d44487237902eb461dfd6f63c367902a9fe3472cb823aab799a4cf3c2a506b1e4185d5d71fa192cd59936ecb32823c6175b9a7262c5ecee6c667906174b63a357781e12997bd8135aaaaade4185d44600264357b3751dbd13afcdbc6c58de40bb164eaed208d2239193ca69297906175a)
    (by decide +kernel)

end CompactNopert231

end
