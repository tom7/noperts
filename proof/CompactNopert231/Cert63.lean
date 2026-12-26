module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 63 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_271 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 22528, 24576, 16384, 16896, 15872, 16128, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21ad764de30ab5975f6ad89b05ed572d419db9bcd176171dc2f689d50e9f1bcf76d32e32102574cbd87694a8b4f69061961cf97a38aa528202caf2cfc2d0a1ed20c32ea9b1c985e356214f79790afdb60f56e14f2a76c8458d66384795a9e1db79e3da418836975fc4f105570fce022ecdc5108f185d084)
    (by decide +kernel)

theorem part_0_0_272 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 18944, 22528, 24576, 16384, 16640, 16128, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7dd4be83e8bda38c8da24eb327473f63ed0de82065705803d911188f0ab8019c34b7531e9d4aa76eb28a82f20dded444a5ea7689148f185d8bd091b5b24c8f185d65bd99155b55e41abd2018cad8ecf1a91e30baed8a74c479aa7f68cad8c6b52bc830bacc)
    (by decide +kernel)

theorem part_0_0_273 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18944, 19456, 22528, 23552, 16384, 16640, 16128, 16384, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1e130b1f2f760bc8abf242a266e4c1791589bbdbd93159e40aba66b428ecc779bce4711823c61755c1e65d8dda24579061762d575526a76ab8948f185d6fe4a290f97c8e17915515ddb06c61365b7659943c830bba9cd2f73ced1228de40bb17aa24f4b11ac52a17906eb3c56ad7549d3aa12186f205d76874f668768915e4185d03d449851f55d9c2ae55c6f205d89dcf8e093df4fca6b3c830bae0171f0f0ed60bc8aa5560eb2a8c9aa5b31b39e1dd0adbc830bbdaaa3d2c4c5b0a8de40bad9ba9d9466aa8f20c2efad3d1a63515b87161b7a02f20dd474b062ea63a7542430de40ba10e5d297a99ca9579061762c6b91af7349c3f7ec178c4eb3a126479b971d9dd8d99a3af5cb1f80bc8375c1a77ce28379155a126479bb65c7ed5793a9ed92ee17906eb3140e7e8b2fa8c35d56790617636c11756e288f20c2ea7502508f3669d5edae4e60bc8aabf85badb8c8b855cabbc830baa0a1fb1f79c769b24c4f61911badc5e9f64eaded20c32be2149b0d95543696c17906ea65fa58e272a365ad7cbd932f20c2eb66ea7651b8a23c830ba0c14fdbeeb3f476719abea3ae155329cbda418658195fcd7ead779dd1ab7574a5edb8550f5b6ad473e6e7abf797935ed20c41b4c7617f621e92188409e4554)
    (by decide +kernel)

end CompactNopert231

end
