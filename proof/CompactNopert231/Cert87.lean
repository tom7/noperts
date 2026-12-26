module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 87 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_401 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23296, 23424, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f8d0af6444623c2ac02a3e1e4dcc17915f560b662b6828d46b8795dadd2716e05e41bbd790b1423d98390e651b22c8de40ba3d586462bd0ab499c35c7a9a64c2c6f205d20bff99f9e2630d15a65ea9e34f20c2e83c8ae23abacbb1285e41bb1648b4c76161652d176c5a02f20dd6fc6857b222311e157ae478a2c5bce57351e470478c2efac771653b69c4e3a749a08f185d2778b95ee6438ad2d9e4185d892f69aadbca6966433c830bac422479a42bfbb3e3bcc55a2b4cbd73ca9e4185dd3039b87d561b8175261172b758b0bc83749fed5ede93fb5a6fce0eaaca8a790617517b9a3d5166b7a7b3c830bacefb76da55a4dc6f5765d0f20c2e82bd015721df64d66039a3d017906ec58d5995e729068a47f77906175c3cfc9ec888cf2055c004c586166b75377d7829578a9b23c61749ff6ea1b4b6b7a7b3c830bb1642ead93a8eea848623c6175828da8f0c6e90ee74722ef20c2e97faba2b37c936da4d3bc830ba62e283a9992fc72f1e5824f66b74478c2eb)
    (by decide +kernel)

theorem part_0_0_402 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23424, 23552, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21901ef6444623c2ade4066383516b85ed57fa1bc3eb489b1bb2a6daf0ab4d88e558eda2d3d9f90580bda274c19d776e82a2db5ade16fbd6365798f20c2e9c7c0b7ead372e0b89524a32f20c2e9fd0007e0bbe2582639d28d642f20dd8807e342c4d7dd82f22beb087151efb3b8ae4d2d2548de40bba632c3d94e9763b26b1a823c61747ab1351596537c71ae4697495a23c61778b262245e9c773dd1a023f923c61741c7347b55bc7877988c71bc817628021ffc7fe51a2d6d1f514975a2965d1bfaabee568d7b4830cac70672bbb4e0db8ba94d78557838047d5f182f22bb50b2c4261ee65d3baa9d31ce88f185d4ec879687681759d8e779061767162711252c63b736bc5c639ea0bc8374f7278a9b367156533c830bb0ae300464de39670aa9471bc8175880547c3c9b982f22bb50bbc4360ae55d33aa9d71d288f185d47f2e721666f9ca7328d9165e4185d2739395ee6238ab299e4185d8bb0135399d772450bc837582fbf7dcbba4bcdd3f6992c5dc0d24c6e8d7d65df8f6906197de00759c396e75fb960f017906e889fecfe67d198539f0d272dcae6d966d0ac0acfef1ed20c32b)
    (by decide +kernel)

theorem part_0_0_403 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23296, 23552, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xee3a011fa9f2e17915)
    (by decide +kernel)

theorem part_0_0_404 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 23296, 23552, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19901c0913b18ed7855)
    (by decide +kernel)

theorem part_0_0_405 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23040, 23552, 16448, 16512, 16320, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf45228f71b0ce47855)
    (by decide +kernel)

theorem part_0_0_406 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20480, 23040, 23552, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x174193cd16a17b55)
    (by decide +kernel)

theorem part_0_0_407 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 20480, 22528, 23552, 16512, 16640, 16256, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3b49d20b46ac105712d013feff4198c69f217b48e8)
    (by decide +kernel)

theorem part_0_0_408 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24576, 16384, 16512, 16128, 16256, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3de3d9b61bcfc854419d9b05b28b93529c92dbda41865)
    (by decide +kernel)

theorem part_0_0_409 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24576, 16384, 16512, 16256, 16384, 16128, 16256⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1db2e111a256136fb27bf2099d761546c0bbfe1bafaf86ec1b71ed20c32d0888f360717f1dfa158d9d0e2d01db77c4a0737ea20f181df5ed20c32c125fb6fc24bd6986074afa6fd4965c2953e94ae3da418658457dd7c6451e7f8dc4ef6c496f6f2ae096ab7b4830cb03a8bf486f22a88)
    (by decide +kernel)

end CompactNopert231

end
