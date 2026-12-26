module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 153 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7771dfc441ead205ab4bb6366179b230ab653b34afa85ee13adc1d74a9ae8bcb9a54a2ed82e6ac52b88e1d3bb0bdce185ed3ba8b87267f4530b56aad58d298816ad54cb7de6960ae7ccb1caef8ec69e783593360316ace6b716dcdcc2b52ad81ed9cc2f5aae2d795eebc588099b9a9dbd98acc175c3035b3985eb558631d2e285899591eb7f90aad1dee2922d59cb2a70e21738b675e933b541759067f8e6542e5ad29c669c477768761ab9bbed755ae209d7220b7d3c87a11cd1bacccc6e1840b4ea9bf19da6b7107c175653b9aa9ad9d5ccc29589378244e08d59dd88ef6a1da6b9b37f138e556a8a89ebb17d98571ca47630c8ae35a4625e9c5d885734cfc6368d125c3871fcd30bb66d37ab1d9ab281d73730c8b17aa63ac6f9396fb3aafc3baf55098f2aac85e76a3271bc618e3ed0bbf1308b9ab3143e9d7ad09b9a1a543062c5ab7e66ab329c3871184c602c8b8)
    (by decide +kernel)

theorem part_2_0_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xeeef6ab7c85b3284898a375b5f9f5a8817d25eddb16f187652d99930da1e71838c51ea4c6ffd4d9b76e1a90998a395473a5f632b06ab8351705c616193761999345a628e54dd5ff0001d1a5cd224ead99bdcd394112a0d8f36cd6a5d295ae315d7070ee91fc86d9c0cea739b8931b4aab11b1c8b38aaa125c3baf8fcd9e8d595511b188b372a9f7b4269caab25c47771ad5631b52a9775afd5b2dbdd25d4726a5d5626d1b50b26aae147de5a9b1172875373159952ce4e6a6d8ccf8bdb49b9e859b52ec25b813e256afb106d49df08be83e6c84d4ae197345c3bbaef6ea9b46155b67318dc722ad0caf66a09c455a8b3fa5339c4a4da90ba5e61905ed55ea689df739276d6846c5cc5df4262acdacdac97b549106d756b95e5d6fd46b04174edaaea816bde1b5cf32af631d1b5754366cb7ba5bd280ca4e09ed62436b51ec754ba9b9e827352ea64971184c602c8b8)
    (by decide +kernel)

theorem part_2_0_12 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xeeee9f9296f5cc3eeaaa5103ab76b07ee23c28dc893c60ca9246095c539cd9a6715535f6d5135de6c4a0e81b0b445eb6be55288c12abaa13fc8a94558e2c3e9c18e2956cddb60c291aad12e0b87ec6b5b38ad2ace719b9f4a470d9a456939659b5cd1456957ef5895d937d8997b496943b11711dddc7cc6936231aa75a54091aad948398f6d5cdaa92313a934341b18e29574a6b43341a92ab47efa20aa35ea3661452775a8d0ffcabd06989c2ebea16fce900a1aaea51f87bca3ee2898a03adc3dad12d1f71f51354975a2e1c12e1ded1bb54e293abf3ab176be9248ace1774a65ecd48acea93e8a62754b5e6aea28dbafada05db1389d71f2791ecdbf885944ce9a0f2b3392bad18c390fc89328984ebd7e18a4aaa712301d95e61db58794f16a5f8ce3384e0971184c602c8b8)
    (by decide +kernel)

end CompactNopert231

end
