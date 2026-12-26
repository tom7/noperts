module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 9 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 8192, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x984c3c130b879f67069dd65740524a2b770c64a6b48accaa50d9574de151fa28e9e10aab0835c4c919aafa63392d25abe6fccf56eb537e04b6c4d9328add8fcb2e41ef2f92435f296c2429a73173bf627182d26b5a52977b5ea5cdf30b8bae50336f0c651519378c3e3e463cd33b69456834a0cd96eae803859177c3ef1a515a0d2a1fb7d68c9810d182dd41336d9a9c6332c507759f0d6bc1df8c68169153017fbdfd28b79c466b49cd57739cd48ef02b9b139a2b02ae156efb869d32ee214ea8bedd5f128ad2894b5f24a29bdc7257271d327a9d15fa7334c9eaa1efe4c572cf2aa9cc993d4e97b344892d5395c35a1a496955b8b6f0c25aa62b551a8327cb3b484809575793d2574d18a2a26a85ea4834c5ea832c4c9317aa6615f0ce2b4aa449edf2617cbd24b525d6abb4ea6992d544bd3c8f38a992d5721b2a8b91a8b12515a5d31da576de7e48d532181d8d5ba9ccd315aa66d2f96e81ebaeada515a5d8c03d9a122b4aa1a2be996291315aa957e4f6c4eb44c56775a8e204c261e0985c3cfdb8cc28c698986ea3f5385c1729966aadaca2930e5827e9f5d8e7a1a511ba1482391e9e4ce071471825d8b2f412cecfd10f70b90c183ec01c869aec1aa04f16c75728c1261d5c001d92ad685df28a2350c872f8da95dace8c620013058f528b5693db1587db1b84dc878b52eb4e23)
    (by decide +kernel)

theorem part_0_0_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x88cc3ccf520e6988d54ee2e3a4988c2ea65e82775882b7601d556c5691caaf11ee6d4678a40ea65c9e91e2954ce7bb1443c5aab1026330f0adc7b99e2d54399acd43c9b139852b3abb058b4b5a362733b4422d3895423)
    (by decide +kernel)

theorem part_0_0_26 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x98cc3c7fc65f85df843c5a97bd1b1be2c6adbc345dc5a105eaf73218f16a922b636fc700292b627560d7285f714ed5aa9431c969ee8350f168dd974f08f16aaa004a34e6f65c84)
    (by decide +kernel)

theorem part_0_0_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 10240, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x262f0f2ee7cd7a3398a537acc2a00f17d489d90489456839adee73a236d3b56419e2b43bf97252f8c9c6cd4226515baad92e66892d53509a4a8ea9e3396c99286ee61764158154decd1024b54d9a882708058d55a4543e6ca353932bb2ba8702dab4c96374b4d977c8041a1592bae7d1ca6a2c2e5048e56557e244d325aac3574118acbac2a64b1ba4462021268858d56edac408b22aa8925dd2764ca0b1ca5c8a7e50bd93931697534ce104b461168aa52414deab9412305b37ad10e0b54b87572147d9c444c98b75480a6bd807d64c06fa69b708379c16934b01a5181633c0883d8f382ddef3e501aed701160174befaf262ccef0b56517b510cb26b8246ec38da38f063924c59dd5196a774370cfa36a78ad2e83dd6399a295522f3e0cf14ab1a)
    (by decide +kernel)

theorem part_0_0_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨10240, 12288, 16384, 24576, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x34a8d2f148ad2ac0503c5634b44dda3fc0389f3c98b49e58c7ac882439312775b)
    (by decide +kernel)

end CompactNopert231

end
