module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 188 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_140 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf3d12fd8d5331aa36cd570a26625428bb46aa3a613b92cc63b9cd6228bad1eb6238a6f6a501d5ef4714d2f1aa636e8a66155b17bca0bb89916c0613da87587b9ada827720513d887634ee911b7dccc144d5289ed62655538e7d5570a326f0bad35b4a417a5571901cad56efc635ac1d66e4945143119cf3228c4e4a618d8bcd2a4ec8273528b6d137678627b553606a66348d34da15584c282ca36e8a6614a2aed58b7828c30b5237634ab75901a2662575ca28047e3b0099d1911134942e92f512cd2a40992614d2e2b93503348dd0ee7368419a4ae425ca3e42d63896c0385ed55b2e9c0bd96f0a9c38a00d19ac0202f6a4729712327c1792235c913a869bb65abbc460d55814337b132b47ccf7d5f5746900284f42aefb2d56d0627b52ea26127a9c62936a36e16e59b44e95370e9717cbd94d0f2866e6965613100b2719be24fbada8296e0513dcd4ca13120b22a1cefa418669555a3560c334a914da5e3960e74c2d48dc99be898)
    (by decide +kernel)

theorem part_2_0_141 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_142 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4498e810b8d502f48dd0dbabd0d38ba85432501d4e0c89430ab1be15d956819a9199a33d0c39ae6f351d275eeabd2818621f538c4f12e70dee699bc2e849dfd6d58172cb82ad84b2a51286538a7982f8354a2176376c8a6017a5a3caa36987405ea2b6333e6283430939f484902f6a9d728aa8c6830bd8a75b9c60a185ed56f6749cf3ea08f6282ccf919a6c582379f95d8142f6a5d8e67082f52adc48692ead24817b50ed68ead1c5e411ec405d684)
    (by decide +kernel)

theorem part_2_0_143 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b8d1dae042d3b2e6923b66913a66f466d2aa9e25abf2c40b44a979e91bc8a30bda975cb9620cdaaa6e72554d61700c545010f149ec14a62ed9b8e515a13060b24cf5833634720a6d2bad46dd14cc4a9a5af36d74b5709a066d48e5867bd92665463aecd376b55ba2f85a9d151b5250cb133ace409c87dfe469ee274f125a62b1f62d389a5ef0d14da92cbd4f894d255525c65bbe05c9d938c648473e4ed2c8b8a6d61036bc15300de26e012077c0253247ab22fc4689b589206d7e12b176b68841a48175c27a789c6832ce496a60f858b59cc52595b524da57469bbe8d6eba97514da575d6cbf82f0534a89c2a28da928a571070eedd3314182f6aad6f8ad60ead38557288bb6b336b8e175a5672f836cceae2f895a756543a4f44dacf46ec8c29da518656b052735228c2d38ddec85e5aae2a3cd42d38dd0dde4af126bc2ab84c17458bb3c6a1734eea94a31ea1b011a00979b478a42f735d6dc7c0e09a058aae55c5acea43163b9a4186d385a7366ac35218da14e42e695295e92819dcb51bda175c3244)
    (by decide +kernel)

theorem part_2_0_144 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_145 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3410cae1acb1953245eb2865739e7eee838bd6574bdafca15ddb5233595d85be4ce0c61eea254a4e5dcf8ccb8b4a1941e396731ce2d595d69a65a37a162f563e82830d451b7504e543c5662ba50)
    (by decide +kernel)

end CompactNopert231

end
