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
    0x19cb61456957d1b74ff8513995eabe96bce14527558b3ba31a6ee0e3349cb2bad9738de0589ccaadc8db2def4122d395d5139102bdd27d10b389df76f39c85d1c2dc8589d572fa7642d2af58e969e2bac6aaa3d069c5a79620131787a22dc263bfbe1a58ce0677f0ce909b9f6dc9a6814b3899d7f1e6769d781a1d7a1a281ab9ac600513c151a671838c5b5cdd1b58eaf320095f9b6e233315d318a2bc24ff6280aa68b4eec11b6e172ac242f66dc00f71fc5c39d473834e51696d8995d406088476bb4aaa6945a994bb5b2d8a84e7e35c8ee5931a7169e570d8e872914938176d59819564062ce2d30ed32958e9cf018f13d996406934c51cae4c665c5b106ba40a59b4cec89dce2521d1e38e102966e69a590e685b0f116b8deaeb0080c7591119b4c5954357f2e5c08d58834da62bb0b89f998a51e3b634dab753ef413ad0379dc10abb35c7bbbe39a6e68e7672732967a3995c35df2e8e63aeffc5b51b6661bb1e340c375af34b059a730dd884)
    (by decide +kernel)

theorem part_2_2_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1317879c523521a3b45f54c5a375b83d64db4d89149cce9e68ddc553e8d813146840c0b9e3265169c76903b4df9e30ad3872d2b014ed701373508e989c62962bc9cc5dc18da93bac1a5e9eee0c6d49dd713db123e556b90b168dfed6334f8ffe1762d1b130df77e31098ec3c2f8bf063695760dac131d87a2e853112a92912bbbdae4eac5a913bba86f890a1449deacce39352eb957996ba66278114c41c7e0ff6cc5777c54d9246297159b17b5cdb2489d11457f5606839255ea1855eaad72264d1ba24972e5968c695ce9968dd5a327a77253270c53f94ef6ca5302d9646cb3f5b3a64d1ba637475cc7b831b925769abe8acf21714de6554cd9326947297e7549a51aada51c8)
    (by decide +kernel)

theorem part_2_2_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98bc3c13178799571f0db13abf77c4b25b2dd105b2f26f4e68b56ea9ad99c26c56774c840a4c5629009bb8e01e83f3c61b159c52b352ebd3c18a2d3bad536c21356a96bab5eb26378f6bb41c43c7878b4e614ac44f12309550678b56ee9b5c66736fd1a7309d3321a6dfbc845b946c4e614ad4465cd92a2754dee318cf14ab1a4f29ae867e83e8407074c4e277e4eb28baf1d68991d570263b0f6ab6641c4e65d928cd8d9b4616a55098ec3c131d8799734a72c2dc916a44e9911579bbd3d031699d29b9cce1318d091ebd2b086fce002299e89fb3a0d00581edb28a4e2bdcf76e6a387aab59cd3428a79352ead1b2ecb16f8d3ca66c8e274bad01a531a25a35271baea2b9fde0a793552ee9f918da612ec4d9b4b5851ecac659cdddcd269df61339b56472e8a63e0eee64a4b1151d1cf257d533bf2d944e62dae24131d879cc999eea3a086934efb53651c8)
    (by decide +kernel)

theorem part_2_2_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
