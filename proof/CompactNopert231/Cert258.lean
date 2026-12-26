module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 258 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c26330f74daa5159557f4861a3928aaed926b9778b6a6f66b5c222a495d65387098ec3dc345acde2c17a3e9c96b56be68511518a1951711ddc5eb1a93af57da43262b0bfdd1bc699685f769b1dd57ce2976e65ca0c334aee97345c3b84c7e1e5bb596456cac316cdc9ba60c5ea4cffb359d7e37cea476c898a82ffd5dd38f105495f9ae6d6e4374530c946770b6c50340a92ab50c64b85afb1aa290bfd97348c88d3273876e4e3f60c9e97d8e6b32e2345c384c661e7098ec3dba4b94f38b150956c876f62058ad2ac45c75b17522834856eee33bef5d298838a57693e29c477098fc3c37a1b4fa34415fd1b38e513b4c154f105f3ba559aaf898ee0f3ddd4bdec8b56714b1c52e92f2ed285aa5f9db3620156356d0fbd6ac71c268ad270cb117ce1985b5c86baf843c5aa0cfc0462cb870ee37ab0617a5768be747c4c30ad2ab873b4b6e54a66a27b52ebc6f3f534e37636f736aa9a9106529a2e2345c4)
    (by decide +kernel)

theorem part_2_3_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_3_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x64bc42c0ea8a49560d8db544800edd3d90f985149dd098b0594612657ad04d52e3dc6098e0593917bba2cfb4e54f658c0a98ace196c65ec708155112ac53b715aac0810e6345420bae90c99e8e724898ac2edc63010d2bd9b3c86545617580f02e490818c51316a74343bc884d3aac12e0230e9c0363184c525d2e04c582cc7212aa671048ad2176298ccd99706b485591be8047bbc89bbe4e281490bb102717376e16367940a05244f08318378ad2e9cf0273a6d816b965244104b33959c4885d0cf2aa26ad54ed1134eab545b0b79750b56b833d6687cb636bc4b84df34e44)
    (by decide +kernel)

theorem part_2_3_12 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1b4ea1164e5664d9c424f811c046ca257642eb56116e90d26ab3a68ed5ea71ea35e9833192222201d3138832eb19a478a5555ac1a6921e49566ae30262c165127aa7912b1695608a36d507c22858a5611344790b7bb838a4a37634c57ae4773fa0cff0cd398b2c9540222939872c49e6d737138a8e677d55eb1c9e99d60f565cf15a5d91de5d68d8828a55b255ddf2b77c5d22ba6029facc88bc5a010d945220de23558306baaf48984acb1bdfa3262ca99162079dbac0d98145a90cb1b9b42ee63c61959d5a6e99a93883380c9cb49db124d47014df1d5a6d5b137dd52e2da01d316ace20eb1c63057dfcdbd131185f1d1ac82638165ad60ea618a57076c28da90f320f4cf76e4f149c4ec56dddb6aeec745a1468c168a8e60ca83ee2bd2c04922c56733b204c702cbaeaba194de2d883c56a84c702ca37223c680c82b6a74a030a290bb5c65a3620e2a54ed1e64988d5393b5aad10becd59640a98ace197966d41c3dd72751c569752dc65076eabd02b48dd8c122c168b0df38e42efde80c988c2ec9def45365be5cf9eb947059857ecb03460c56a48ed7ae0bdc3597225a70badb5f718d230ae1d464e44)
    (by decide +kernel)

end CompactNopert231

end
