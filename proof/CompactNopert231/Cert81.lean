module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 81 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_354 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22592, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x622179afef5f3923c8155f5a86b1a55a30ab46503394ec68da25a1617b557fe1f3c518eb29c8470647122fd3fe05e413b507f10de15590b738f589376c5a88335c534429e4185db80d0615bcaee5c73e8590644f205d21c)
    (by decide +kernel)

theorem part_0_0_355 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22592, 22656, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa30877bd06807003a37927d4833b0bda277a0cd20bc6ac011ff6ff35e7edcab447586425031a1980f9fc63da41865fc00052bddc56cf4ca9fc05e41ba20)
    (by decide +kernel)

theorem part_0_0_356 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22592, 22656, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d64c1b1461ef5e5af007444cce2018f6882ee42479becc000bc5e1b9ab6a0e66f3a682f20dddaa3a8c02856cf2c5bcd6f96b4478c2ec77861d5920de455642479ab6e558cecc8a0b3f0b4187906177382d0ee6a2f09d95a6f64d90bc837530ead522b44e35dcce3bc830ba58756a915a271aee671de4185d0a8f8ddcb8bea6b1b3b4d879061763bc30eac906f22a88)
    (by decide +kernel)

theorem part_0_0_357 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22592, 22624, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3110bcd6d55986648df87cb60ddce144490d63c830bb22d3c4007368b911de9762e91bc8174caf1660e2653e30e6319e69c53c830bbd747f316892ecf6e1ce314f32716478c2e8397b418d8df536c8995e45a3d4f20c2eb9299258ac57b2ed99c661e4185d527745b59f7630dc1bb5799754f20c2ea07d62156651f067512d6ae6290bc83762df916208a3888cec450e1e4185d6a27a39146eae74c738811074ed05e41ba89bcb533f4ae4b4c68ab4cef493c3c79061761d57cd078a528a21685eed90bc83753a5f86bc719813636d367265d3c830bab6e5d90148b1fb37174587906175a257fbad80f6b1d6cbc6e55b4bc830bb16bf94ac70f3997ec1108ebf5076de4185d1b524b0c371634c2e751121c8de40bad1877f5bd8f0d9e40aa7f8d1cb2e08eaade66933cf0a941ac790617575c7e864b35664dbb2cca08f185d6e69c98b17b3b9b199e4185d4eedf35aee70c602362db49670995e3c830bbea7510d37f3e64b686e17906eb44600264357b3751dbd13afcdbc6c58de40bb170e26c10811c2259cc428697906175a)
    (by decide +kernel)

end CompactNopert231

end
