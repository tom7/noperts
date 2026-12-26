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
    0x32dddb8c334ab8c434a845fd40cd4976ceb1600a067b8006aa146a94cdc176466cce7f162499855682ecdad26912b0b464e93577213b76216ed4a70184f6a472f12d7ae4d45904f6a5d9db39240f779c3408bcd2556124e8c262c164e240b1924d215c28fad569d724daa8a9942ec1504bf8eb4caf354b483c8d0b90fa35efc831299c9c50dafa32728489640c9c97e64d3312ba619a57013382e00574994f1b2ac82638164131c0b2b16ac6fa8e6bdef4bfdc5f2533685f0001b9c8ca8e44599623a690be00d82638164dc8)
    (by decide +kernel)

theorem part_2_3_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x964aa00f125b8daf606ec0e690bae42153c4f78bcfedf53eeb1dcf3b0d2a48c4097159d30c4a4aaeaa355ddb8c33525d9c6b133504f4aae2e5a619313d2abdb486561ca6d407c6974a8417414381696cf076625257836cd44b2a9a098a5c4d8c5ca7b25a9586f59c4ab520305ec48e711aacd39)
    (by decide +kernel)

theorem part_2_3_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨20480, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1de59eb23160153ad85d32185d7a57f8de026e8d532185dfbe38533185d92422aa0c291aae80d26bec3bec62164c2cc16b86491bb221b41386a148d5473ca08330956cc549c6075e497b16a9f6189f326430baf8dfa3cd9544b34a428afc4f283148dd5246d36ee41a42ab84852f759a76748c4ac91c8c4c8248d528cc6e5c0108cbe4eacdb52f6f2484f44a56310656eceed3f02ab662a6430baf63be926bb49a47183248dd92f5dc31a42ab7c9f6e3d0d1226430bb252b240c291aa22ce367141a42aa3364d4c691855919c1765bf69748c4a975ac249dc6f840cd23764763e1bb408311983926ec262313b3e4d46691855b02ec9230aafd645230ab2453d3fb6d63baa73363a54313aa37a05f572079654a84175b93374241c4a2e412923756433a413b0be051312777451d68ca544a4ac157ce616b5d663de1d289e03631c2f6a5dc6865d30bdaafad29f43a189ed0ba8b65d53355f6ed6dd99e71e6153150c41b5cc7a9a579db587f4452df29be6a801a7b45b364f00689316a49494c58a38c41f5bb6112cb27f18ffe8d1a03c6c6184c524e1b846ce6c965cb4c1de1bcf982c51dd213160b468e3e4c5edb2058b4bc0827671be417b55956c5a)
    (by decide +kernel)

theorem part_2_3_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2fabb4a459aa4503b618bb86d31bc7321db854d2524a195d55753040c94aa2c78edd64c2f0cad87ee99282ed1440e52ed2d3e8ba6aa67250656c262c165d6ee5cc3d2abca85ea4bb2f412d8f7cf1a89aeb0ccb8ee19b9499a4677a0)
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
