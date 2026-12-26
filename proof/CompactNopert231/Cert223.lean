module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 223 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_21 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x13cf064b40abdba314cb27a4a19545ab22c5ea91a6831c5699d4b662c54975c09830594c58bca14a24df6ac5da4f4a11a85ea2b500a746f1709c50a51173fc0ac1a5c155738417ec3aab4e14367a1bb6dcd1935462db0261416518b539bdcb0fa139aaa55e868bd450c401e7315829b14aaca88956bc6712da14855b3e7d6416a5571ca1662a5dda0f9bc363454274261016463da338951585a0a6ca8b9e79226214839b38e0434ab5592927e6980ad6e788074c5a60ca2a41161328326425552f1ea60e7ed24d49999e7397b92eabf1a2cc0a568c4eb851b30cae39e57a172b54ca2d34ae024141683e866451a61aad40ae7950f14668a4ee8861a4991d19da32506c2c638fba7a548b7b578a74c4e31431175a22d0c75303eb4512deaa65139a51717cc33452accf2fb6f8ec8249251ba682862f226234a5f4e884613080b2)
    (by decide +kernel)

theorem part_2_2_22 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xd76ed7142c54a82e6cd26d559171515a90a33edb334efaeb1a7c3049d94e57d0f6617acb85f2f2a2d51841aa77acce04c282c998665707b64818a4ae419f2d0e3c9962a5232e192a78da632c56a756e3ef164b1e868a82eb8173a49ca9500f0d2ea54cf22ea8a4419473221f344c42ab6ce87912d269944ce48df20989059415105295f5b00b8cf8ef15a82d48cd675eac82d5253268b69ad79315844c5426a3ae5d88e5d144d225a313b19b6c2a9bdb0c56dd6544c172128cba574d990616a92e4ab68b927387a0a2a57ffd930e2912ac2624164e529996b9746a2c89934629631105d2616a6d64c42a8c54a49889559d6f145274a0cf937af231461644e43fef9c7ac1393004a65130a549a1daa656e5a9532889d5cab020cc0b148d484f390473ddb33c52ab65ac4989d2926c9a172dcc714a52cda1d6209cb126a41ed64ca2774293323960c71499d9990a1de907149cae4dd9c53a907770669c52e43368846130e0b2)
    (by decide +kernel)

theorem part_2_2_23 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
