module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 78 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_339 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22560, 22592, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f283f36906ae84991e6abf76cdaf995b07521327e4ed22dbc830bb18e0ac6d409561d5aa45689c6bb99c77906177be151eb0b53536b5ca71037902e913d6cd8cc8f12a9e84991e6ed40c4d2ee6aedcce71691e6e19c7b02f209d6858228028a6d32bdbf56395f4f20c2e8583b5b5cc56069364b2ba4e5e4185d0a5bee5e63beed5a9b0cd355229e4105d9eb66c66478954c8)
    (by decide +kernel)

theorem part_0_0_340 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22560, 22576, 16384, 16386, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7419a4178d5cc2aae32265672a49d7cdc8d94478c2ec)
    (by decide +kernel)

theorem part_0_0_341 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22560, 22576, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a126479ab175f6a198c2520b8e21194bc830bad3f751a204bd9c10f64796e94d3c820ba3ae8d58f0c1b134b0458df90bd05e413a91d83f0e0c6a1b3b1143879061741)
    (by decide +kernel)

theorem part_0_0_342 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20008, 22560, 22576, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1108a865a0efb2cd1610b30c580f617906ea772f9cd763873009b14da3b394cb31e4185de2c8c229a6b696e45cad249214478c2e9d7b031a35a96c8b2b925212f20c2e93eac8bac64a6d4e64b6bb2d32288f185d9d74fcc386ab74e731c55e090a82f20dd6a1f57cd078a528a21485aec90bc837517e4f67c55567b456997ae7953c830baa6971adaa7c4c52dbedd55ed2eb6f20c2e9393936f0ac5de9f62b41a7a5e4185d8cde2944158af1eedcd832fcbc830bad1)
    (by decide +kernel)

theorem part_0_0_343 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20008, 20016, 22560, 22568, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xbde783dbb7909338977b28d4868b13c81756c9c96b191e3597160042857e50878f20c2ef410aadd58ee6ca628f9caa88a0bc8277a08556eac773653147ce5544505e413a38b2308a69ada5b9172b49248511e30ba41a2f01b0508d275b0d316e7cd39dbc830ba68dc02c142309d4c34c5b9f54e76f20c2e925abd53621dab0eb82efdd35be9e4185d9802e314b9f43484ef4bb1748de40bad84751ea651c5a7aa11316a11306de4185d583b6b60d8636d13d2d13ce5e4185d0b076b6b9b0c6da27a5a279cbc830ba1023a1365a118159ecce677e17a83f8f20c2e9e833482f1aad0867c672421542e36818328153c830bb02)
    (by decide +kernel)

end CompactNopert231

end
