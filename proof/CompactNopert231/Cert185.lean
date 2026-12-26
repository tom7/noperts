module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 185 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_128 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xcb0b074ee6755116a5380cd8a4e29538911d58315e053c5ab74c3b4da1262713a8686ec85d90c6208d8acc29437edd9486aa70b6a7962d598529713eb684988d55eacc835444ab4812a9db376c2a26a82e96cc2f577464944c4e175660460bc14f14aa9b23925a755c8b8b42ebc20c66ac18a2d5ba53e27e7c14d3054dc125b3ab62b39856a8d053c5421514c9eb062095d814526a4c5b54d1d7297542ceb5983df2054ce4e28ad869432ed4c3b707ac99c84e98faf112a2155374c39f9fb6a95145c6755cc7dc5a4cb28b9d513cdce459c52e9c456259c92ea61e47d703ca01b5b3caa153795d876018f0313842ce2a75391c51a25e72452ce4a7505226eabd8e4ac794145c974b4b382e1e4b362031a2d13af2dcb17706e9144ec4da9b8e6a88551f1b35073237ab917ae4068b56614a417f09a2e13b1e61db61162e0ba280e9162e571a3fe0dc50aa3aad4d82164e561b4c93a5576924aaa4c1409967255f74b79c914b252a0c7144c4)
    (by decide +kernel)

theorem part_2_0_129 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6f3e4a1463da2baed15d861c5a944a69a1cca357643c52875ca9b3233132f9bef83d420e37815b38a0e61eae7b150834f443c5a974c4c5d0616b8a888d5738a888b877494978769f76c5946442d0a248325e3809b1ce4d416d16973831b10a98ec6610e2955a803be549817d7c0f9e603450730e563264f74add482cdae544e261ca738321051dab528e2d33a63b4c8ab6671bc0a9944eeb4130439ae51b8837350ebdbbbaa9698e6e4b5f9736d5da7647025487d2a54166cca314add8dcd341e2305343ead99ca295236796931b4aab34c7245ff4113368dd6f4fb91e8e6d91ccebed26459b55884)
    (by decide +kernel)

theorem part_2_0_130 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_131 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_132 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b58f4d49d0af69b64bc61759a6df7892e02e2c1c9c71521d4f7148769f95a39e773586ac754a281ca391522cc291ab1b873b6b30285ea56248cd0ae6aac0a17a56142304c9b92d2cf86db89b820000e4caf23d1232f0c67754d0a3cf8a9246105a13160b2f90837c9851d3946a485d8a6b5799a28615634e4e8db2691815635136656f95bdbcc18a46e83bd7f669d08246491ba47b1998a2651543d0c84988d58da09fe517140f52a1575b029f34b2372a9078549207c144e34f5b34b9092bda6cb043654a2304a131c0b28cc79a7a57152302e0fc6888)
    (by decide +kernel)

end CompactNopert231

end
