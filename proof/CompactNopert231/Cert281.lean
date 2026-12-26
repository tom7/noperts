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
    0x7e956ebc4565c986ad6f208078cd662ca2a23449846d8ceb0aefa6345664636ab04c182c9a4e2187410b15aab81378659c529dbe271fc4bd0b15aab583939f8f2d02ae714351a75904c282c9a07d1a6c658ad19a3e7725b94a350c568c191a17f06b1ec8d1171285a80233599ce9ae214a5afa09a4ae70715a55763c9f0b9954c46a96adcdeb822e29460a8ca6613631a0d338add4fc005b5eee08f788074ca2b769371f50ce64899c46ea73e8c8cc99cb60f024c87ed19ad238a19f7907798d95f48d5d3076c492d2d0e919f175e4cb27ab18552f216e0770e433e4923aab86d5722643556c74d99bcc327a5d9f7cf0a6630ba9c16b4cb56b914c76902be2928658c26101645ddd9732ded040312753264b2371367351c3b9a64f56bd57ae252b7e02cb067253adcef38458bd392bab345e90aae04c382c9c1244613080b2)
    (by decide +kernel)

theorem part_2_3_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xdaa079590b24abf77d95c2ec8167c42ca2a7798fad660d97b05824534a2a79a98c6384c761e5b436eb1a57182bb0d19829b58c2e32a5100971ca7f76b48bdc1779a4ee2559a5d88a48169986c85957345ee54ae6ebe5fd26e6982e9c42de00c414c49836e2de8f12da87c5a60cb14c5303eec6e29be0e2866eea339dee71e0f93902f699d284)
    (by decide +kernel)

theorem part_2_3_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1b54112cd6ab43b56177918db29012fd2d3cc285ab3bbb011d24ef4f45b44175a61639c30b96af611a22c42d5aa9bb70132cb17a8be0860b9a27de92b3b71bae124cc27b57f9f38b83ae5e45a14a83c6138e17dd04e7e8d5b06b685562dd57313d8ab07a71dcbe2d02f709d6e39f92f34ea2ea7f295d4dab1eb50836b8f03be0816ad56a38ed54ac8171d5688)
    (by decide +kernel)

end CompactNopert231

end
