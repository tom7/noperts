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

theorem part_0_0_93 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30c4cde86e6a836a82ee3363a0ac185a91ba6cd3b55440b469459f6b43dd18da15014c637036f524cc61751efe248c2ab923b9c35bae0720f3175e5a85f98a47283036a5050db90586c53ab2443c6174e8d4fabdd18de80bb86d350ad0617a06e976305530bb7b4e103cea17b543971a394c8e0c2f50dd6e311313d0dcd9133185d7f74895f9f1da76edd71cd2175d79f01fb55330aaaa1eb20c6a42b29db8cf0d9b054954199d6f789850a92a869d73789850cd2a87ca62b767a7e8e7ae377a46175b5e1e44dfacdd230aa5c2aa3d5b476c148d56b9ca3ce5fbc58a7b3052313af736f51ba54413d21740af9cc2faaad62a91882eea4829342f59bcbcc56c910556a39356e288a181575af4d11da3a4d2a5e51bbe7c2506878d579556fe7a0de8568a64080a98dab67ac55e818412b38d6aa96edbc0b8c644bbaded4e61bd48082db62b7753b303d4374d45986fe1a993a6253369aed1b7c01ea18a56e2a9b620cd62d37142e40ddb8c94646f59c37a8c714d61b9a20cb92e8ecab35e5135e7ca37b901941b6c927c80d9d39a2c3d6461bda20cb1bcdcceb6930eb0beab652ab5ea18836b78a51e8627a15a4d4d4c82f25d580c5e37713a1309ed40c36992f6d669e696e1ab6b57b0620cb21b988df8e576aa584f629d6d04c302d22)
    (by decide +kernel)

theorem part_0_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b6e0659b9b234620b8307c2bcf746d10554fa3c338bf0b348256db253ae7059559ebaa12184f6b092a413100b4)
    (by decide +kernel)

theorem part_0_0_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 16384, 18432, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb0d165a66a98f030c9d496d96c30dee40836d24e44110c3e8f6457a62e4f94530bc8dee40651e88a3d82be92e77ea4ef3318abeb74e37b9040db8cd4ecfb6637b88ece55bd9313d0aacab50cb82f121c90c17b46ee6aca05cb1a8112c5db85ee13b36a3c6706de6827a02ea6729690a71c9a5bd926d21d601c2f50c52fd015f6c8278155d4050cc205e2565d8aec594c430c4b736413dac506db183a0adac5849aceb513d8a0ca1b)
    (by decide +kernel)

end CompactNopert231

end
