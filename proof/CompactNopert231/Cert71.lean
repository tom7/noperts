module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 71 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_304 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22784, 22848, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3110bcd9002fef502f22b15a745a3af37c6d0b42b7ac85e41baeba7cc8b83b093003c992b1269e4185d0e41529c9683bc4ba45bc56c3e607d85e41bb7180651c6d32d405ed54f9ab6899176d36a5de750f20c2e8868dce768e182f6aa54bbcb0d1aaa698ab1ecd14be9e4185d46def8cb942b2b34cf61541cbc830ba12398ec6c49ef18b4d9d6dad9066298f20c2e93d066905e355e00b6492bc382d03c32a4532478c2ea30f460e61280abbd0f8d7cb6e4d871e4185d1141d3e4b8bc431cf58f43e08f185df563378bf47d6746ff709aa294cb23c6175470dd551ba55c2b259de4185d96454290387a2b4e114e17906eb43110bcd9044fe7102f22ad7b84de2714fa39e872187906175cb8c0328e36996a02f6aaee994662d10c6bd63d0f879061778b2e5a067710a197572e8290bc83750249ec97b07e4e6bf9846a4a9b4f20c2eed94262fdfc62b37ca385e41baca98beab78c3f333aaea0717b209a4b1e4185d062efb70d6c4a33272d4a87906176578d04b7c5d2f2e99f47a06f205d6a064d4f644467902a9c76dba2cb4c97f2c2e6678cf030b7d076e7906175661c2ab2da44b9d1c8b8de40bac136b73c9be678a64c4fd59c1887a19e3c830bb2fc1d42a7a72ccd9c4a8e5091bc8175a)
    (by decide +kernel)

theorem part_0_0_305 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22848, 22912, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1e299ecb353668c2ac0e5385a1de4bb8b91761fe08a0bc837458405f3a369d385ed5726c00e04da18b8a3a0bdaa978f4b32312a2c0b2a332e30d145bc830ba81f8cb8dcc5a23272d4a879061759b3f800c4159694a881b6bc2af5d11e326adfb93d252a4ce8a86d91e30ba210ec01ce924a463391c2f20dde2b3dd8a0587b3572251d6ba729b0bc83751220bb07e3895e40aa8f1930d8e7e4c70da2dbb63330f6f20c2e9cf53b932c2e346150bbc830bb163102c967d8228e79dc5e06f205d706963aed391d1b139ae17906ef5d0e1f15d5545bb9c36e3da67497706f205d47d1734d6b986db49a77906176529f16c0da5fb23a44385e41bad1093ecc0ba05488db1957374abe72eec790617503b372245a7346b5ca710f20c2e893e481d20358b4b45d90d80bc8375a)
    (by decide +kernel)

theorem part_0_0_306 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16400, 16416, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21123cd)
    (by decide +kernel)

theorem part_0_0_307 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x67b01f1ca8b1600352eec53217b44eb39386e5074de5bde18e82c4536aab93af20c2e8)
    (by decide +kernel)

theorem part_0_0_308 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf102e1b48255f63bee576fe86ab1052f46504cd99a593b769aee32e2b9ed20c32931f67742679d67c3a1779061753f29ed59be51c2b259de4185d3d86af4f99eb8ad2d86f205dd31958ebe72c7dcf4491411e30ba40)
    (by decide +kernel)

end CompactNopert231

end
