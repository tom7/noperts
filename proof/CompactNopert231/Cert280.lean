module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 280 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3d6b25e3506670397179456575c71cf8153378aa03464b43bb29034724ea102c9692bb1ace1f9ad03cb34b28acaed9b079a0925a557953ed2dc0b15a953d608a89a1613d21d1ce51515d8e9eb5cab203d0861a51525d6897b10a4477cf9a4064c5e5766a8c4202df682034a2958148c525bcda7e6dcb216601b87601e517a912ced566ec174354a2b099f2fddc7b217e840c627aa65150e613739969d6e64f507de5de58c945755e73d8f3c2c8a9140e85b993551f79481412525dc38adb3bed7a2169112d6604e4a4ca197b225a4a7f9b9d0c3170801f687e1077dfd7ca4117a861b7ed842f4ab10a277d6d966cc7508ee55ce450caaeebb9a91407b6e93900832091ae952bc20327ad25b644179376d706a8e899583be6d6c6832c54b0d3630262c164f4e8c4a541d754f6d8337a9f05be38bb7e76205ca5a598d04)
    (by decide +kernel)

theorem part_2_3_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_3_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4d8d7a34c56aaf8256b3042876a392d2e9652146be726bf1444c5630cb14fe73841ea40a4e374b265fc4bd1315a531672d3f84989d2903e5d44f4ce052959531385b0fb38b4bfc2ec82264b5574a438c724aaecadc8f04e570aa6430bacb313d65ed8b5131185db6589744938c2e97e48e50725a5406a331eaab60ec3513150dc9b3e83daa87cb31a4e17201b337713b0d706938c2e0e1f6642e39a4e15244f8b432d938328e7e925a48efce0a6724c7ae2a4dd1afaebd92364b4e88245e96a45fcd2d683669cc2a8d4113392c32ed1704998557c8e7ae6978558c26141656bafbc5af5c6ab5cbce44746ef0a496b7a1738a481b768fd24ce2a42365b37e9266156e9d794d330aaddb6c0f46da6b626cca2be712864803ee5846730bcaa475ce04c482c84)
    (by decide +kernel)

theorem part_2_3_99 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3fa684f5abdbede5425d45a2b418b29f91dae0888ad568cc1ec821a284a258c0b1a5ebfb7db6505911599b137de3a310ba8bf3b902c56833512671db6c2b9b9a62b43616d884c282c9a1ee51e42155c4aaf53071da915a5560671f28baa68ad5c6cd5f6a658ad0a92b85f441efb24a2b2393ec697b5f40208c06db78d6cc892d28759d58e5885838a4c5776c9e8063d670075a7db311518aebf221d4c122932822a722f152bb2b49eb478cb8a08e829881f377acb89149f9de858a4c42f8bd8f2544e2b707d4e38571301ae6cbeba9d09100ee9d02f19290e4dc9c584c482c8262416886c6963749159553e7509315a5177c82614164bc8f97cb0659456ee0cc6d14e2c965524ace4cb1b0c83a7742c5617202fa04c482c84)
    (by decide +kernel)

end CompactNopert231

end
