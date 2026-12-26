module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 228 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x19cb61456957d1b74ff8513995eabe96bce14527571a77679ace2b49dd75b2e71bc0b139955b91b65bde8245a72baa2722057ba4fa216713beede7390ba385b90b13aae5f4ec85a55eb1d2d3c5758d5547a0d38b4f2c40262f0f445b84c77f7c34b19c0cefe19d21373edb934d02967133afe3cced3af0343af43450357358c00a2782a34ce30718b6b9ba36b1d5e64012bf36dc46662ba631457849fec50154d169dd8236dc2e558485ecdb801ee3f8b873a8e7069ca2d2db132ba80c1108ed769554d28b532976b65b1509cfc6b91dcb2634e2d3cae1b1d0e52292702edab3032ac80c59c5a61dad8cec95742eac5c6a36ac2f4f2698a3945ef2d8c6d32a8c665c5b106ba40a59b4cec89dce2521d1e38e102966e69a590e685b0f116b8deaeb0080c7591119b4c5954357f2e5c08d58834da62bb0b89f998a51e3b634dab753ef413ad0379dc10abb35c7bbbe39a6e68e7672732967a3995c35df2e8e63aeffc5b51b6661bb1e340c375af34b059a730dd884)
    (by decide +kernel)

theorem part_2_2_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1317879c523521a3b45f54c5a375b83d64db4d89149cce9e68ddc553e8d813146840c0b9e3265169c76903b4df9e30ad3872d2b014ed701373508e989c62962bc9cc5dc18da93bac1a5e9eee0c6d49dd713db123e556b90b168dfed6334f8ffe1762d1b130df77e31098ec3c2f8bf063695760dac131d87a2e853112a92912bbbdae4eac5a913bba86f890a1449deacce39352eb957996ba66278114c41c7e0ff6cc5777c54d9246297159b17b5cdb2489d11457f5606839255ea1855eaad72264d1ba24972e5968c695ce9968dd5a327a77253270c53f94ef6ca5302d9646cb3f5b3a64d1ba637475cc7b831b925769abe8acf21714de6554cd9326947297e7549a51aada51c8)
    (by decide +kernel)

theorem part_2_2_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f04c5e1e2d9f84f16add04ff39c10d152cda7c52da11e2959d6f8c840a4c5629009bb8e01e83f3c61b159c52b352ebd3c18a2d3bad536c21356a96bab5eb26378f6bb41c43c7878b4e614ad40f12309550678b56ee9b5c66736fd1a7309d3321a6dfbc845b946c4e614ad4465cd92a2754dee318cf14ab1a4f29ae867e83e8407074c4e277e4eb28baf1d68991d570263b0f6ab6641c4e65d928cd8d9b4616a55098ec3c131d8799734a72c2dc916a44e9911579bbd3d031699d29b9cce1318d091ebd2b086fce002299e89fb3a0d00581edb28a4e2bdcf76e6a387aab59cd3428a79352ead1b2ecb16f8d3ca66c8e274bad01a531a25a35271baea2b9fde0a793552ee9f918da612ec4d9b4b5851ecac659cdddcd269df61339b56472e8a63e0eee64a4b1151d1cf257d533bf2d944e62dae24131d879cc999eea3a086934efb53651c8)
    (by decide +kernel)

theorem part_2_2_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
