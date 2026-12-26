module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 49 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_180 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22272, 22400, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x330d1dcbb66b1a46b282b017904ee93573bb4e473bcc46389e40bbc0afbae54f26e94120e27902ead9cad8e4b35e75b07aa54f2f2082eafb8006f18fcd698395c14aa42f209d2c1b15644c620cd8d44ef2082ec5eedeb4586da058d9ea743c820ba73ec1069eeaced6d9e4185d8cdc6514fae34eb4ef73d879041748ec187c69bf9f6bb99c713c8175aab0b46769b8d70bc8aaf9b4d6253b687fb13a253f2f2082ef9e153867938a9cb477ecfb247882e8da6a5257089c5594c47882ec659e9966c75965a4cf2082eb46903b4fbbe5f1780bc8aa8fff7e06b2c94acf25c21e4105d5ab99b245d55ec336f124125e4185d1d934534b92b8ab2988f185d6994726690cd35bf925198b1a68b2de4105d2176ca24d98f678e8b3c820bb3a0cd20bc6aad74da08318baeefd7bbc820bb1a)
    (by decide +kernel)

theorem part_0_0_181 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22400, 22528, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e3558f9ca69a1b06d68e027f0f2082ec)
    (by decide +kernel)

theorem part_0_0_182 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22400, 22528, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc0089e25adf75eb31d54eb8e9447882ef198a9afdb4027b64bb85e41ba36a5b8d35ee33770d5253027902e9)
    (by decide +kernel)

theorem part_0_0_183 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22400, 22528, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1c4796698a8a56b3582f20dd5c788b04b05eabb3e6e443e5e4185d5af97b20955bec23aaf541a5e4185d06fb84abafb6479061762de5c2ab6afc58af20c2eb598da06f6662b6f2982f20ddeba49c8b943d654706710a8e942b23c617749c90dac4950e52b05e413b303086ee74754d58305e41bad1)
    (by decide +kernel)

theorem part_0_0_184 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22400, 22528, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb97095f9a6c3d22cae4747cbc830bbbf566e5c552943a67d1e813c817523c599e28163685a5be27a97906174cae1975031215e97fd7ead97906174aa3efdd8442d772197811b52f20c2e8c023630dda6c6172ec5a405e413b19b8ba210d4c726cdaa690f20c2eb4bbc36066c34acb9348ef20c2ea93f9dea34b465eae7c057b2f2082eab7c77022354d6bfd8d5e1e4105d3808f18df4d18eb3b1ce27902eccb9a1f2ddb0cc152ea59405e413ad1454c996541ea54c661672c3ea17b790617513e4f6483694cb2b6678be89d3c830ba42ade8dca28b020a30ba754b2f2082ef14971c45374f4deae4b608f105d318362acbdb0e19b1e8dde4105d694ff4bc0d55d5f5d6febd0f20c2efa868db1e853b4df4f38de40bac5e814e9e6e1a5ad1dfb3e4bc820bb830e93b370356e55b9aa2d22684f205d2b3b33e52ce42cd8d44ef2082ecd25df2874adc5594c47882eb4c10d60552cd50de7462b31f197454c7904174a6181b3a4a2bcd03497dcf92f20c2ee5b6efbbccc6233285b85e413bf3003758f9da69d9c29680bc8277e806ecb3d33ae12b05e413a7012a3d61d145d67639c8f105d8b1dd6c3ad46abdbb5cef2082e85f9b0868c636ad5e4105d68855f0a8641650c99198a5c3c820bb18eaaa09113678e8b3c830bad1)
    (by decide +kernel)

theorem part_0_0_185 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22400, 22528, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1135fb792a2b3c81575c1550b3b1343563d1cb017904eb)
    (by decide +kernel)

end CompactNopert231

end
