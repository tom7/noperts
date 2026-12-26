module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 72 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_307 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1da2e42b62cb70c05ee57840fe729c766bc2ac31cc69b764c17b55e103f9ca71d9af0abd746f312615a7ea530674950282f20dd10d4e16a270dbe3d63d0f823c61778b16d73cbd70dc885cae3a42505e41bb079fd54de537af2d9e4185d68a0ec3928b6cb36d9ccbbc830bb33483b966b9df899cea224396bc4175a020161f0f1ee60bc8aa470c840dcc51e0b3ad6eeedf3eb2d4b01e7906174b3db6493d66cb66e2a890f20c2e8e2b3a389d565b6872553b6ca72cb0bc8374d5c46716d70cf68e027f0f20c2e8263772de164b6b10d16033fcbc830bb1197a3b18b05131e7d3bbc830bac60d3b06b4385dd017b956e56125fc9a8d5e71da4d08cf4f20c2ec3877054e453325bc528c51237902e98bce3325a2dcce34182d012f20c2e9a38ece2eae19ed1c04fe1e4185d3c525b2d458475ad9c52380bc8376581085c0e5ecae38c5b85e41bad422479a4e5e7cc403b0a98c5ec859834af6f20c2ea2ff318485674e9a182a043c830bb13b92610d9e5592ea41de4185d64d3b1c0ad6989a30681de4185d9532c8a60582ce309cf1d80bc8375a10f3727b22233c8154ed6cd68e6897bb4d6a975673d3c830ba8ee4ed91fcc7b68dbd8d30cbc830ba36a214892ac1b6b9e7454063fd11e30ba86e76d51c4c1b5ad85b335cbc830ba09af538152d30b460d03bc830bb12eefd6b4bd74a4d3a43bc830bac1)
    (by decide +kernel)

theorem part_0_0_308 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16400, 16416, 16368, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x40cba9ec888cf2055)
    (by decide +kernel)

theorem part_0_0_309 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22784, 23040, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x403a5e1ddcec17915)
    (by decide +kernel)

theorem part_0_0_310 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22528, 23040, 16448, 16512, 16320, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3f262a265e4c17915)
    (by decide +kernel)

theorem part_0_0_311 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22528, 22784, 16384, 16512, 16256, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x9ce3ac5ddb78d856d9d857a42f689d)
    (by decide +kernel)

theorem part_0_0_312 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22784, 16384, 16512, 16256, 16320, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18869f2637855)
    (by decide +kernel)

theorem part_0_0_313 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22784, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcd21ef31b478a23746808fe5af105d)
    (by decide +kernel)

theorem part_0_0_314 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22784, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x46382b1b5025701cc8f3631c158da812b01432fe5a02be2dcf3e00e6ad149220ebda20bb341d43895a0e48962ad6deff9d2cf78f54f6904196fa8f3c653d8c001d37ba1590bda275c222b83363513b5e156bab2d011d077aed84b0e59657c69df6d0bc827668e979a6fe7dc2f22b2054feb7eeaa6bd7974119433fcadcbc4dc756c31ed20832b4469a375989e4550deea8c0478588d1ab19)
    (by decide +kernel)

theorem part_0_0_315 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22656, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18f469f0b88f4438edcc918cb5e20bbd066905e3560177fc5fe25f0f67dac48e23633e85a680f058a0335ed20c32fb4a11985e35600c7fe9ff66c56d6d9a722d089072a349f1a832335c68a73a4d4d7b483106d97b62f2095460)
    (by decide +kernel)

end CompactNopert231

end
