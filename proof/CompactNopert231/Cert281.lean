module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 281 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3f4ab75e22b2e4c356b790403c66b31651511a24c236c6758577d31a2b3231b558260c164d2710c3a0858ad55c09bc32ce294edf138fe25e858ad55ac1c9cfc796815738a1a8d3ac82614164d03e8d3632c568cd1f3b92dca51a862b460c8d0bf8358f64688b8942d40119acce74d710a52d7d04d2573838ad2abb3d4c5d88988d52d5b9bd7045c528c15194cc26c6341a6715ba9f800b6bddc11ef100e99456ed26e3ea19cc913388dd4e7d191993396c1e04990fda335a471433ef20ef31b2be91aba60ed8925a5a1d233e2ebc9964f5630aa5e42dc0ee1c867c92475570daae44c86aad8e9b3379864f4bb3ef9e14cc6175382d6996ad72298ed2057c5250cb184c202c8bbbb599ce9ae2456764a91ab638d0946698bc2eb76b7a126714e7cfbe745330aad4ef38458bd392bab345e90aae04c382c9c1244613080b2)
    (by decide +kernel)

theorem part_2_3_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xdaa079590b24abf77d95c2ec8167c42ca2a7798f9d673521896d0c58b94679c58c6384c761e5b436eb1a57182bb0d19829b58c2e32a5100971ca7f76b48bdc1779a4ee2559a5d88a48169986c85957345ee54ae6ebe5fd26e6982e9c42de00c414c49836e2de8f12da87c5a60cb14c5303eec6e29be0e2866eea339dee71e0f93902f699d284)
    (by decide +kernel)

theorem part_2_3_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6d5044b35aad0ed585de4636ca404bf4b4f30a16aceeec047493bd3d16d105d69858e70c2e5abd8468599882d5aa9bb70132cb17a8be0860b9a27de92b3b71bae124cc27b57f9f38b83ae5e45a14a83c6138e17dd04e7e8d5b06b685562dd57313d8abe105f1139cd1a7105d6e39f92f34ea2ea7f295d4dab1eb50836b8f03be0816ad56a38ed54ac8171d5688)
    (by decide +kernel)

end CompactNopert231

end
