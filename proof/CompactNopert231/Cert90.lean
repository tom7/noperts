module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 90 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_422 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19648, 19712, 23808, 23936, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf72126843f6a63f2179157cccd259f08b216923c2ae306adb44a85ed5718356da2542f6ab16124dca05a357d5b2483ef46e73d57b11b21ad0de40ba88791624de6a0284c03cede8720387f63c830ba38b665ea90b4df5921381f9d223112d50b3242f20dd13ae99ae0e5ea6d31ec479d601ecec2f20dd0b4e156ba1b7902743da17017906eb7eca51d618ca37290bc8abe128a3dc6c3391e154cf74a73cd85deba174b3e63dd3c830bbb7628d0f27fdb0ceaeec73591a7637902e9c007108234616837d17d387a83cb23c61746392c02464b93c4ac538de40bb11cfa8fc60b95ace6a3c8e1e4185d66783a3bb98a68daec91cdf39fea0cb204b9e4185d4a3945db37878eee1ddcbc8bb4f20c2e8eb002185ee6b41c8f483405e41bb300a52ab5ca7736330de40bacbf8dc5a855f337017915cc1b8829f0a51f17ca2584a46f205d5d8ab146d26bb9b1988f185d7d74cd707af49676f56f631af0d5637902e919692cfe24593b88e8bdb0b485e41bb12075c52c37b0b95349bbc830bacc53e3dadc09538da8578b3f8e37ab47961e691e2391bc8174117f534ae43d30d3994748d2f20c2e98a900a87f6fb82cf1d77be1390bc8375fbee013bd8d6a579061753)
    (by decide +kernel)

theorem part_0_0_423 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19648, 19712, 23936, 24064, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc47096a40d8c237eb32c86a4617718356da2542f6ab8c1ab6d12a17b5579fc057aa0b25027ac7af8dc86cb79061759dd502954d7b22233c830bac8ebd9a835ecb69ee1d95f7be42f20ddd30d920a9a2610f91f2c488494478c2eb063228126d73c4ac53bc830bacfaa9a73ce3bd3d484438de40ba03f98bf9cbe6f3ab0d96938c21971b07b52073ddfc5cdc2dbfbda418659b54e95ce6c7a137eb32c823c6175a)
    (by decide +kernel)

theorem part_0_0_424 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23808, 24064, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21123cd84598c67aed88f6ab20d0458002039dbaf21bab1eef09fc0bc8374763484b2fa8f2545623c61744)
    (by decide +kernel)

theorem part_0_0_425 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23552, 24064, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x697536029b6c468d5)
    (by decide +kernel)

theorem part_0_0_426 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19776, 23552, 23808, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1c520f7f4e919614982f20dd)
    (by decide +kernel)

theorem part_0_0_427 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19776, 23552, 23808, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x653b4d40edb5b8da85603b7f89fce406f1845fd9b3678824f0750677f8ec75ed20c329)
    (by decide +kernel)

end CompactNopert231

end
