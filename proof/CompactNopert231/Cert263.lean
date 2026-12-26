module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 263 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x32dddb8c334ab8c434a845fd40cd4976ceb1600a067b8006aa146a94cdc176466cce7f162499855b64308534ab36d93a4d5dc84edd885bb529c0613da91cbc4b5eb93516413da97676ce4903dde70d022f349558493a3098b05938902c649348570a3eb55a75c936aa2a650bb05412fe3ad32bcd52d20f2342e43e8d7bf20c4a67271436be8c9ca12259032725f99346308afa819a570cb9c17002ba4ca78d9564131c0b2098e05958b5637d4735ef7a5fee2f9299b42f8000dce599d79c0a62c29a5719b382638164dc8)
    (by decide +kernel)

theorem part_2_3_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4b255007892dc6d7b0376073485d7210a9e27bc5e7f6fa9f758ee79d8695246204b8ace986252557551aaeedc619a92ece35899a827a557172d30c989e955fa72efcf9356baa050c4f8891814381696cf076625257836cc31e786262971ce317a97d578bddb7390984f625f138acd39)
    (by decide +kernel)

theorem part_2_3_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨20480, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x77967ac8c58054eb6174c86175e95fe37809ba354c86177ef8e14cc61764908aa830a46aba0349afb0efb1885930b305ae19246ec886d04e1a8523551cf2820cc255b31527181d7925ecf019e2d53ec19246ec5514400e3f5c0eaa7a053f2938c2ea92369b7720d2155cc0546f70b42b0032170d0b2349c2ec91c8c4c8248d528bf7063f7243b30042d1720ebbe82c54a64b18a56eceed3f02ab662a6430baf63be926bb49a47183248dd92f5dc31a42ab7c9f6e3d0d1226430bb252b240c291aa22ce367141a42aa3364d4c691855919c1765bf69748c4a975ac249dc6f840cd23764a74a042ac3d3fb54c938c4ecf93519a46156c0bb248c2abf59148c2ac914f4fedb58eea9ccd8e950c4ea8de817d5c81e5952a105d6e4cdd0907128b904a48dd590ce904ec2f8144c49ddd1475a32951292b055f3985ad7598f7874a2780d8c70bda9771a1974c2f6abeb4a7d0e8627b42ea2d9754cd57dbb5b76679c79854c543106d731ea695e76d61fd114b7ca6f9aa0069ed16cd93c01a24c5a9252531628e3107d6ed844b2c9fc63ffa34680f1b18613149386e11b39b25972d307786f3e60b1477484c582d1a2a5cd68544c5ac01e7671f44d78959a6c5a)
    (by decide +kernel)

theorem part_2_3_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5f576948b3548a077845b955dd25da59292075d55753040c94aa2c78edd64c2f0cad87ee99282ed1440e52ed2d3e8ba6aa67250656c262c165d6ee5cc3d2abca85ea4bb2f412d8f7cf1a89aeb0ccb8ee19b9499a4677a0)
    (by decide +kernel)

theorem part_2_3_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 20480, 8192, 16384, 8192, 16384, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2be2b9ac394e55d66afdeb2a514065f9d716e8cf72494903a59973db75c1c8a9240eb8692ef76ab5f73ab8dd8d0f26642a4918256eab9f5d11ed45486077e399897f2dfd750292375aceebe3c501352b1b9c62b9cae2a5bd602a1ad2fe72)
    (by decide +kernel)

theorem part_2_3_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨20480, 24576, 8192, 16384, 8192, 12288, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xab3755e8988d5932324d0fba6fadd38a98a86f09d9cd9e2fe08dbaed2edb3840c98a86194b)
    (by decide +kernel)

end CompactNopert231

end
