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

theorem part_0_0_349 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20008, 20016, 22576, 22584, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d1cfe8fb10a23eda7832b22ad3c830bb879344170ab83e18539e1575603c9ad7401c2f6abab01e4d6ba00e17b553ab01e4d6ba00e17b55c1b800d794ec9af8b2b6bc2a93c566d6d54d3d78f3b8b06e1339b617906e8066888eb58ad20959ab01e4d6ba00e17b55ae80be746d3a70bdaad7405f3a369d385ed549d0d92c686da98644cab23d1fa7906174ffe8d65a4755b33467985a83d3c830ba6d54750b4d80a74bf0d78e3b026c6da6ce4cba7906174e86c963436d4c32265591e8fd3c830baa87dfdd829cd70df311d1b50a9e4105d07af1bcf45cf1c90db5b326491bc81761ffd1acb48eab6668cf30b507a790617482b5f965903d0cc2c1a12afa8369e4185d579ee6b6536b639b4a3ccb403c2b7906174ad7b94d63a3cc32f6c1084aafba0e71e4185d09d632e8a2ed14dad7dbb36cbc830bb02f3dbd5a4f5b299f2d1efccf9a7906175a)
    (by decide +kernel)

theorem part_0_0_350 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20008, 20016, 22584, 22592, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x63c1b06f05c4135d1cfb00032bebc302f70dd80689c3bfa982f22ac679d74d8992d834b0a094969f56f20c2ea9df93774c2b0ab9c6cee29aca790617462e454c557e3978f4e967c47aa23c617624874e485d5f5318f9ba643c830bae29239146eae74c7378d27626d0de40bbd745fcd14cfb843410afd3dcaed637902ea73bf4d78e43026c6da6ce4cba7906174b27525de1112aaf8605ad6aad3c830ba4f5d300d159fe10a08afe7babba1bc8174698275c45b1452cb9faae3693a2d85e41ba597a8aef0869557c302d6b5569e4185d3a3656346e5319165723a3e5e4185d2475d258a553735e978dd2bf4bca23c617633f0d4229ab0c6deae4b61e4185d688)
    (by decide +kernel)

theorem part_0_0_351 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22576, 22592, 16386, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x82ec1f8e257902ae22179ac7ce53582efd8366d534879061763)
    (by decide +kernel)

theorem part_0_0_352 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22560, 22592, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x74e6ac6f96b4ce5c85ee57a735237cb5a672e42f72b879344170ab83e18539e1570f26882e15707c30a73c2ac22479b9d01d0dac016e17b55ae80be746d3a70bdaab4c8abcf3abda1558a869cfa78d600051eed0b2d0318357b75ee185d30a48c746e0d0e17b55ae80be746d3a70bdaaeac07935ae80385ed54e562aaac383478baa6f351ea8c4cb84ba17b84e9c1a00d79bf6507590bdaade11000681ea5bcc5f1496b5e154abfedb6c0c23693dac8f2d528a79041755ff6db60611b49ed64796a9453c820ba485b2f24ac6078a65bd7fd0a35fa422e3c830baaffb65af306da4f6b23cb74a69e4105ddf9146701660c70a2f4c673c54fb0bc8277a102a9ba91e9ca9441b1ed56692c8f105d241d3037b9546cbb4c99f72da3f91bb13c81763299452484b747cb6b664c92f2082eb450e3557930bc4ab9bde391c3299f77000e8d7d51fbb814342f689d801)
    (by decide +kernel)

theorem part_0_0_353 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22560, 22592, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5dcf4e288f6855ab72dbb6abc652156003e4841417b46ee22179b11061bea05e45564fa7ed093d1c5bb5595323e8fede4185db697c76d379dc1cd4791c11e30bac8ccd2d6ee9cc366d534879061748700)
    (by decide +kernel)

end CompactNopert231

end
