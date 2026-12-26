module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 94 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_451 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6caf44b28169d5c4758c8a730b4e474cf33269c8aacda7880d3aad753176151a3d16d205b1ae3445e44b6853146cf848756d3326857356d899f719af499da54c6cf97622281c31d13e625fb85c72b619d59a9473a338bb0a47b4a176022c481cd673616bbaf49d5360cd79ca20dab5549a8cad5aa9d7e934e5554cdbc896d0ab9b4f101a75530130e0b4d2c3c82d5ab58f2ef09a618b56ebae6107113f0a2e2d0352cdafda1d5708d71681d31b87945eb55a8baec9ab0ab271a4db3ad343b561750098705a3)
    (by decide +kernel)

theorem part_0_0_452 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x78c62b36764b89aa69c62b3ab0e36106c16e43c5ab75200f0e0b4)
    (by decide +kernel)

theorem part_0_0_453 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_0_0_454 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 28672, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2070b1108cbeee82b755d039412c1038dbb08b750ae81caec686dd030903add57329d339a7292511c2d32ec60cd34123eae69ca097296eaa33206a771b794ae6acf2a6a83b7b1e13352f5c40c6dd96e69412c132300de893d8ad82caecaac2ee23c1a5752613120b4)
    (by decide +kernel)

theorem part_0_0_455 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 28672, 16384, 24576, 16384, 24576, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a8f6ee0b860734eecc23fa1ada055df2405a8bde3385a75602569dd1853cca8305ed3bb014b73822fe1728ded2bbe1edd7587bab8171eade87b4a274c00eaabdd9d6b7cec7bb5e50bb1525b59537c6cc05d72086bc8376d14cb4eac5623daa985f16bc2ab8c31a168c2a4cfe4cd7906ec46ab5120bdaacc31b59cbdcd04f691d94396db17637ad44f691d21f269cdd6d8cdd50d6a3da413b0a3b156f8adae15b2ce27b48e90548bb3caf71b5e70bae513a66da9685549ac77a27701a665648f69c52c34bc3a8da6c0076aab9d857cd0ac42206f691d30f2217b5583abde39575c429f4b6d409ee6bb0bd4909ed55a9016b5a5ded96b5821a5398a49369776f8a973da14906b13dcd392d87b5d8784ed7d5ded12b0f4217b558817e85ffb2a09ee6ba88100d2f7b0e9b0bd8d9af385d6b79873d9a146d3abfb012d9c29441b4e576a0024373111d59be4e39efc1c8f69c7295ea23b4ddab29c1599d9f5c94e9329db90c83b9a414a8c80ea5fc477b42ec0ab6b2eaefd1af385d0d644d41936181cd3bbb4a5b6021dc054c1cfccc2877b5582162b71dba92d4f0735da5d7a595e49cc560e69dd25480636c08f550af4ae6dd466ace50cb94309af16616acee885dd3781e3e2060d3ba9a)
    (by decide +kernel)

theorem part_0_0_456 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨28672, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_0_457 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf0466cc7296d40bdab720afbcc4b20b96a40f3b6fa8300d25cbc80c16acceb0130e0b47a547b9690d16ab9aee09c40ab133a9172d46950098705a3)
    (by decide +kernel)

end CompactNopert231

end
