module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 96 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_467 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 18432, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x829a6674ffaa35630bb4183da67102944017d4b42b42baa5d04ea1af51c61b5f5482f3730d0dac01f2d880bd2ae6a4b1befa85ea56a75e45a9c5ed657a841743147b722617b55b0c4d784f6ac2e9a4f814074f64bf8695acd4d24ab3dab50c36cae8b3bcfaef64a16a86e8171a6179b39932b200e67a8c95b605ebdca0d8bdd221ec58c20b68cb4e517555b4d6b3da30bb33db88637b5570dd4b22ecdc7d1af185d78ad79b1cf8fce17a95e2a138493a520dea03a694e9a5f02a75e50bdaa75d0e5713ea075caaa7a42e8beca027d30186f0aba4e3f3959d301e155d15f7a47ac560501781587aae240c008763aa82f62b21ed89942a3e4b81bd8ab8f83c47e802571bd8ab311203cd83687fb11e302b1b1e9bcc110ae70cab0cbe25e9ea181de739080f0ab1e23618aecaed2959ed181dcd105468165426f06fefe68b322ef6a86eb854fa104d91bcde8b370c9179676ac3daa1025671f2f2e4765dc23b30a8a1adba1cfcbdce9af50832b811a327073d18fa35eb0bb9b32cce0703cfdce3c3ad6285ed5a856d4dbd1ba5eafd2ae52289ed506501a)
    (by decide +kernel)

theorem part_0_0_468 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 18432, 12288, 16384, 17408, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d5ffa5e8142f52b61cbc80798bc812582d58ddfc52feaa737870bd4ae19af14a2ca91b1180c35b3487f40dec5025341e70809daac81adbd186cc7ac6196018748d801d27b2357c1f74f1b1971919220c97b16a186d4d1c26f203589df84c62a4fab15af5a861b72fec5e7bb9e817b54ed0bef7fa240228a17b16e94f4b5423b40a86ae35dbb985ea57277bd196942f52bca89a8635015263170dddc6e06a2a42f52ad0)
    (by decide +kernel)

theorem part_0_0_469 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 18432, 20480, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x405cf23c088819cf559a73356a1865)
    (by decide +kernel)

theorem part_0_0_470 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 20480, 8192, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc1e9dd7e250a86ac4c1b51da9aa230ba1e78290d430ab56fd37b4cae0cef94ae17a86ec8fc7a34e285ea55922a09a1403e3f71aaac3856a56260660d500aa1a)
    (by decide +kernel)

theorem part_0_0_471 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 20480, 24576, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f58ba80be9e279486a472c16ad23962625c2e293a0d716a432b)
    (by decide +kernel)

theorem part_0_0_472 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x258145d926230bbbb914ef2652f5281491bb017ce3dabedb12ee6cff396ce3829219606b6c315d85106032a030bada)
    (by decide +kernel)

theorem part_0_0_473 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_0_0_474 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26330f47a16415a95e6ba04718466142f52b22562322dcd51585d8283e06fd83171551585d505a8c4eaef68baae2c0ba9c19781d8815a96fa6d336f4ec931585d9de6e764b8a42ea707b02a617a958126b16ae4db9942a49dd9dbec9510aa5c1026330f5eb4b1323c5a9770caa1b648a4eaa83e10b3863a280a67774c4e1761371a51a8e2b49dd423)
    (by decide +kernel)

end CompactNopert231

end
