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

theorem part_0_0_453 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20673dbc568597d463df2b34e41865e7236c89930b4e57059b4)
    (by decide +kernel)

theorem part_0_0_454 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2fbe89a722bca689ac42f574a95a70baa3a5e7a935670baf8bb20fac553ccaa31da51ba4b951cfda6d38c2eb6b4fc9a70aadcfcc273468c2abd377ef48d18550155df8ba344155aa6b0204488fa4e9669ca2769c9e1cc4d2aa241f16be53a611a7105dbba55819d6a209ed0ba1a44ac7f46e3955f4f306848baa05cd3b63a46899b936ed830bd5ab385b1f9393b40884cd0ad3aaab153b8590353ab4e41ba193e374da70a608da49ebef6469c8ae97d6600bf8ebcf234c69335e720a549a098605a4)
    (by decide +kernel)

theorem part_0_0_455 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3657a25940b4eae23ac6453985a723a6799934e455748be4171d56ba98bb0a8d1e8b6902d8d719baf2272c29895cf848756d3326857356d899f719af499da54c6cf97622281c31d13e625fb85c72b619d59a9473a338bb0a47b4a176022c481cd673616bbaf49d5360cd79ca20dab5549a8cad5aa9d7e934e5554cdbc896d0abcc51ac6768554c04c382d2695f14d710ab58f2ef09a618b56ebae6107113f0a2e2d0352cdaf9eddca84d71705d31b87945eb55a8baec9ab0ab271a4db3ad343b561750098705a3)
    (by decide +kernel)

theorem part_0_0_456 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x78c62b36764b89aa69c62b3ab0e36106c16e43c5ab7520110e0b4)
    (by decide +kernel)

theorem part_0_0_457 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_0_0_458 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 28672, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2070b1108cbeee82b755d039412c1038dbb08b750ae81caec08ca4faf903adcc6730e574470b4cbb18334d048fab9a72825ca5baa8cc81a9dc6de52b9ab3ca9aa0edec784cd4bd71031b765b9a504b04c8c037a24f62b60b2bb03e832fa3565552613120b4)
    (by decide +kernel)

theorem part_0_0_459 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 28672, 16384, 24576, 16384, 24576, 8192, 16384, 12288, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a8f6ee0b860734eecc23fa1ada055df2405a8bde3385a75602569dd1853cca8305ed3bb20321eec2d6463ca1777c0c834cc85ab57b4a375400eaabdd9d6b7cec7bb5e50bb1525b59537c6cc05d72086bc8376d14cb4eac5623daa985f16bc2ab8c31a168c2a4cfe4cd7906ec453a31271c2acc31b59cbdcd04f691d94396db17637ad44f691d21f269cdd6d8cdd50d6a3da413b0a3b156f8adae15b2ce27b48e90548bb3caf71b5e70bae513a66da9685549ac77a27701a665648f69c52c34bc3a8da6c0076aab9d857cd0ac42206f691d30f2217b5583abde39575c429f4b6d409ee6bb02d5105ed55a9016b5a5ded96b5821a5398a49369776f8a973da14906b13dcd392d87b5d8784ed7d5ded12b2736a8617b958817e85ffb2a09ee6ba88100d2f7b0e9b0bd8d9af385d6b79873d9a146d3abfb012d9c29441b4e576a0024373111d59be4e39efc1c8f69c7295db49905c7576aca70566767d7253a4ca76e4320ee69052a3203a97f11ded0bb02adacbabbf46bce174350c6ddd35e3ad62b60e3bb29f291e0e54c1cfccc2877b5582162b71dba92d4f0735da5d7a595e49cc560e69dd25480636c08f550af4ae6dd466ace50cb94309af16616acee885dd3781e3e2060d3ba9a)
    (by decide +kernel)

theorem part_0_0_460 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨28672, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
