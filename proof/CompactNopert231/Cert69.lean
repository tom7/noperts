module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 69 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_292 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22720, 22784, 16384, 16392, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10992d8ea76136e363cf90b10686f205d774ca331588635eb1e87c3c830bbd74753160ad16b2e16984d22e27617906ea265e757a0714dabf583ea7a9d4f20c2e9c5ca40dbe8de2ae44b6193527063960de40ba0e5c9701d5914166e2a890f20c2ec756778ea428c79f78e4e89a5e4185d6a1b4182a74681902328a36e90bc837579dc6b64c9b1ac127a711d97906177d591a64ec7f3352e52d41d43d0de40bb982bf3130ae5bf2d6c94dd491e30bb0ed437ed5d79b999c6b9e652dba23c617587a7a9281b7504ed21330f20c2ea7ee481eb2cfb460d03bc830bacb0be9c54928036cd3ea74d20265dbc830ba06981f7367b62dae4d3b004bbaf7d8de40ba117a672a25a1386add6750f20c2ec698a8ae7359c5696cf20c2eb4610af343c6551588c36ef017906ee009ab8ae1d5129b42edca1217906eae71d8a3b557a2d5a1bbc830ba33101a581ce3dd28241c8f185d98470554de538ab2988f185d69cda32458d62ae3ddf9662c979061778a6769b4afd3e5a4e165037902eae7c157c8ab4b5c22f572272f20c2e84b32c73d2369e676c6d79aa5e4185d96b3312d72e390b9e8721823c6175a23ae405729f12f96f5725b037902ef610aba8b6cb37d74bb91e30ba14bfbaf333d85a3912b954c97906174cc265acb4359b91381c952b927437902eb)
    (by decide +kernel)

theorem part_0_0_293 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22720, 22784, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f3629328fb2e860bc8acb4800eaffc1b8a3bd2ec5d2478c2eb7594cbec1ec3a50483bc830ba1c)
    (by decide +kernel)

theorem part_0_0_294 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22656, 22784, 16400, 16416, 16368, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x105d83f1c4af2055)
    (by decide +kernel)

theorem part_0_0_295 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x201d2f0ee6660bc8ae22179be50be5b4b00cffaff6dfb5892b8e7f41f209637b48197110bcdc442f36abf88175ad8019ffd7fedf5987220e07e0215c82af44f69032e4333e819b0db39acb29c1c91a0bc8376009c40aae927dc7b93724f6d505e413a42ee360db1a2cf1d16790617445507f10de1559c61d10cddb0cc166e193405e41ba23)
    (by decide +kernel)

theorem part_0_0_296 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22784, 23040, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d472905e255f9bf3796cf30c50851cdae56b79ae12d69ed20c32b7adea373376ccaf20c2e8ba41b3cbe698eddb338cc09ed0bb0107fc3fcd8e39b7a642319a2f3616c6daba6958f6906194425fe8a6b53c39d1c8bbc830ba14)
    (by decide +kernel)

theorem part_0_0_297 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22784, 23040, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8c705636a04ae03991e6ee10aa5397f6c1ab6aa9bb4a0a0bc83756eed51b99bb6657906176528b7598de45531eb08eb0255a2bd6a336b2bc85e41ba3424c8f35f58fb4764b2ef1db46521c2950744deead34b231ed20c32a953ef779f3b0321e810cccc5f513b1e4185d0dd70d66f20d54cebebded38d8da159ac5a89979061741)
    (by decide +kernel)

end CompactNopert231

end
