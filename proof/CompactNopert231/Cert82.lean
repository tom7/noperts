module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 82 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_365 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22608, 22624, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20b035f240b44ab9b45c8904c2d9ebbd2e45b2f20c2e8df03f1da7219af0ab8fb001bf2dc2c5428d617b55dd3800fbf3a3a618fab6bc2ac266735139390d3485ed555b3c2addce0d912d70f06ce8eb2de4185d56fe0edd1c06436b4f0d9d3af4f20c2e9d8ea7c04b7d88d1abeac72a7953f8adf7a4e6a332e82f20dd336a1ac5dcd4eec4e8568dea4dd05e41bad1112d1c0a388710f4f3c793713288f185d677618e842aac6f8d0015e53d556c63c830baa4e408517368c916078573c90bc8374e46d46363894e3226579168f53c830bb984a4d0fec9745ae9eb2eddaeab617906e9d30f464d6b712467328e91a48f185d8c0eb7559aabf3d2d55d73a4bc830bad10e57a93c41558e5336a32344ae001d8123da79387dbb4db27932a15aa774c9cc609ed2065da8a2a68a8a6a8d11954af66b4478c2eaf1b9d6c452a8a225557a6b2f20c2e8022)
    (by decide +kernel)

theorem part_0_0_366 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22624, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8121ebb77b15d161dc0008001e2a885342f68dd)
    (by decide +kernel)

theorem part_0_0_367 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22624, 22656, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1be07e3b4e4335e1573c0e8d980560bdaaef81f8ed390cd78558448f377b9b07468dc70ab516daf0ab842006bd4eb35e2c535e1557477dabbd109a3ab611aaad5156de4185d238d55e4c2f12ad1a2f09aff80349e99578795553163e682ae46105a3fdf80b500b014da74ab96bc17b54415b29e475629f1ee0e26c1c8f689d801)
    (by decide +kernel)

theorem part_0_0_368 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22592, 22656, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6781d1b300ac17b55)
    (by decide +kernel)

theorem part_0_0_369 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22592, 22656, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f36ea13cf740b46abfbd7ce48f2055cdcb6dbac4af80037ff17fd1755c9d0b8e4c788e94528a01f1bda40cac4)
    (by decide +kernel)

theorem part_0_0_370 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22656, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x22097adb6142f6ab8885e6afcd8ecf1abc81569528c0b44a7caa04d87a9f42881a0ffd6bc4176010ffb7fb2f4f6c959a3ccb27a7dcd15c01cff31ed20c32c05a170eabb14d846ac8047de63585e413b507f10de15590e0)
    (by decide +kernel)

theorem part_0_0_371 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22784, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x15ae1662a63cda0b43ab7bd0a282f689d)
    (by decide +kernel)

theorem part_0_0_372 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22784, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x66eca6de6a8da4558fadac2e7bc0dfb6fa47ef417605d8f6882ec0807f7efe50dddf4317148566177ad45462c19fa69d373da418656d1ea58d1e41aa89)
    (by decide +kernel)

theorem part_0_0_373 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22720, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2cd224f53dd4deee145e62472232daf105dcd168f0d4bc4ed5edf93405e41bbde0a8f985a9a9a29a13780bc83748)
    (by decide +kernel)

theorem part_0_0_374 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22720, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x38784f6ec95d999ce16368669af59e648f68832f5d21eab5546157d2ddebacb7a1bc817701cc8f356e597a949a5bdab73126d5d9726458f20c2eb2aae14faa82d9cb2de5752e4bc830bbc5956b0a9cdc4a6e0d592ac91e30ba40)
    (by decide +kernel)

end CompactNopert231

end
