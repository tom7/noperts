module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 67 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_283 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3424c8f360bb74c97935aee0443a36000681a6c474de5db86a75ed20c32f88000d6bbeef5ca34d1cd9217906e85fbeba36939add9ccf20c2e8bb58f9f33a4c00c7ff4ffd9e68c8b1888ef7722ebc2e0e1bda40cb0167fabfb9785b95ada1e499373f168fdf6a7bd8f6906195676b419299678e8b3c830ba13461502a374ab855cabbc830ba0c047fcff152fb3ba41612596c6658c68a53da418659e94dd66279154f424c8f360159ff55fee19eef08fa82714669b54e56c5ff65ffa9fe71bd56b5f65997ded20c41b78e0a3282975abcc46d964e63511e30bb00abfecff7b27f93752245be2d46afd36616914cefaf6906195a84ba93bb3f78f5a41bd56d9694f2082ee02289e8e462f71b8355ca9227902eb52f13b42b5cb6e1aa4a61e4105dd642587d2697bda9e570ba9c949b13c817635959a07fb616ccd2aeb7d26485e41ba0f48a12b266d3365b4db8de40ba201a7fcdfea62c33f5a74d28b6a5664b65b9c573d75b3db3fe666d7b483106d8038ffc9ff43479beef3dfa313c45ac11a9029acf94b1709b541252cf3da4188369e85299d2a6ed9946f205d13e3db68c6f22a994bd57e40669e6abc9e77906174ff20216ad8dab579061748)
    (by decide +kernel)

theorem part_0_0_284 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 22528, 22784, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x43c1adec786cf20553f3a4d94902562cc19c621a194f20c2e98f22f02252fb06bd5bbc830ba0dedb9820e9396198bcfe9d97906174de17012618dab57906174137ea702c5ea763cea6779061762659e9a971b12d750cf20c2eb89afdbc95159e40aa6b82f02917b0d9599e4185dec655b3b9212b59ac17906eb45f909920d2534cad99e2fa274f20c2e964cda63a64a54ab0517790617419f2dc6abb0bf757679061762e331436cb89b58a55f71bc81759)
    (by decide +kernel)

theorem part_0_0_285 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22528, 22656, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7419a4178d59b0f16e102f1aab0eddb0bebfa5b272d4a8790617630ba8d4c1ea524834d7acf32f20c2e960d8ab3863a268c1a0779061742afb786abb0bf757679061744)
    (by decide +kernel)

theorem part_0_0_286 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22528, 22656, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x684991e6fc20002cd786e6adad36f44f0a1bc8177d29bacc4f22a9e84991e6af76f5a3c32680d1c04fe1e4185d5ae8b347786e66c6a2779041762fd72aca8f20954ca0db438e65b0748b318e5192f20c2e8)
    (by decide +kernel)

theorem part_0_0_287 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22528, 22656, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x186dac819cf6982833c830bba628711aa4d9ba2e9cf71ec91e30bb800b890d8d5535eed4ee92fb177637902e941db713361a466c7a3779061762bfde32b62fc58af20c2eb4afd5c28baab0d7559e4185d587b3b58a65decf38eef3d65e4185d5cf0ec05f60574fd6f4443c830ba0e7470456d661aeab3c830bb349a3aa1b4b71565311e30bad1)
    (by decide +kernel)

end CompactNopert231

end
