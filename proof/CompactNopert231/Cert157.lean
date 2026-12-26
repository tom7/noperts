module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 157 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x58e0ec179319c392c98ac6e9e488ba2764113158dd8e3d191e2955b6b623e82ac052fae1b8e2a4ba13060b22091932266beb891ce291abacbf2c9013040b143771a5ad1581f6a11d581771054b147186d69e5bd23c52abd466d33a19e290ba9c0b24c426b7d9315abf7eef47249d520614c46aa8f231a4d0f9ad004c4ca99c543941ecd23362567d08714aad987848b44c46ab7bd13400630d6d36571a2554004e7e135193fb3fe3f758e2c524350a8bf64f4b594678a5566d85c02761c45531385d4e380cea9e1a518e46c56975cbe110c01545af162c0e8e7d6b31b0048a2d5a654d710107346d89c4eb6306f6e4f013c19b5109668ad271cb34f4cede7d4342dafaf16ad2d8c12f394d5906db4300afa8e2d3bac4)
    (by decide +kernel)

theorem part_2_0_26 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xda79314dbbd133905d49a6a370f72a7d533905d08190760e51b8ab0d933185d7d92826a85371b56bce52faa6710badd9a03d90e995d54c860768c4151ab10eba9041a42ab8c6eb105e9551d0ad79a62b54d1522646a30cc017c5a1ec77ec990c2ec669ab5eb2b82062b4bb24216d57a0d2f081d6cf17b54d58fb280daac064c9e304b515d6c6352158f4ea9df240a469075d137296c2f0d3ab0494d217437257e835bae054ce2174026d6da08998558968d39d2265155d08e240795d48d5959a2fdc3d6e8027a9da019945eb4a2d6dde4dff01c2e9560971e7248ddc7f27130246ac7a79c8714aae35ba8417a557a7d755b42c9cc7b457049e977a9819f340286ac55d148c2ac69cb872e4653c3f98e0955eca3f4444a82aabf085c4689d3ad9c1e51c1690caf1b1c809dd670e50c543765215736951a902d5a9da5b81f5e2b047d42d5a9d294f38bbecb0aec5e30728dccf7acb8c1230daced3905695569aecee468b1de4063c1a9763738e105476aa38255a3e6e431a42aae7881670e66f81550185d937c9cea54cb40b56a7505bcba9a46156199c20ad2aaee18e6d10f05a70268dcb972e04)
    (by decide +kernel)

theorem part_2_0_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
