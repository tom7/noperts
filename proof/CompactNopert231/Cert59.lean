module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 59 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_240 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22336, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x38a6773733331e765af0ab63bb98a3d31fc3eb1b645a485e413af452050ff26521f9d4f6d1950c96f2082eae9ef857617cb6c20932265dd2a5bc820bbc63af8d37f3edb6732e27902eb7a589368757904ac4c0eb7559aede232cce31454bc820bbd720c8cfeda3936ecb32823c4176157f1b813641e5ddfaf77904175a1a8e1e8ed371af12d16e27902ef2b146e259e618a108ddcba9ca0bc82771e5aa9bba651980bc8aeeb1d4e4d2cb9f570dbac6cc4a23c4175062fcf6a713ba7054af687c059fbb7904174b2b7229478411b8cd3d2d4abb2ce931e4105d2a6bf3f7802becf85c0b6fc796256f2082ee4433eeb5bbd76970e3a9b499a13c81741eb91a56826d9d9b76498c11e20bb15bfc06dc86319cca8d76b772b8ede4105d68c2c1adec888cf2055d470f4769b8d78968b713c8177bb0a9bf419c74f9aabae74923c417700817d38ea1275abb57d017904eb5de82ab7f6599128ea0871a9ea82f209d39dc5a0e94dab663324e13543297627902e854e8a716610c61d4a977904176251ffefa336d24165d5b4c3c820bae26af6f254567902af360a338b33f60fd03a2cb96299585e413bbd4753954a0e795b36bb2d32288f105d3b532c95ab6794386a929813c817625975ad25872ae579b8adc3c820bac8)
    (by decide +kernel)

theorem part_0_0_241 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22336, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb1dd9c4de990220591b22d242f209d)
    (by decide +kernel)

theorem part_0_0_242 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22336, 22400, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x14e63aea160ed68963d87e104e82f689dd305ea0027a734a41c2d4f94b447882e8)
    (by decide +kernel)

theorem part_0_0_243 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22336, 22400, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x29acace2cbc9a68f27f703603509ed0bab46e94b93ecd102cc63745cbc820babdd4d20b8d0263430540879041748)
    (by decide +kernel)

theorem part_0_0_244 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22336, 22400, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2a59e3ae95ece34a19d7cdbf0e8ec2f209db10f03163d38f90f5eec5f85f427902eacbf4ad9e954b619e0b1468453d5bc820bbc7828ce1a90ce64a7cd9b68d33b647882e8e833482f1aad5faba2580461b2b33c820bb1665cbd6774c630f29344e04f205dd432587356b2b919c16fcac595db13c81750eb8f23ecfc3508fed936c05e413b36a70bfd75a738e1df9662c913c81771b4cf9d55b9ec025e961ddb9832c2f209df5199762c5986cb69b713c81767a0af5966a4d6f4f613c8175a50f8b20d5e025edcad7790417635a15c4ecdefcaa9c67ddd3c9ff735651635b7dd56354aef7bc831065055de0b708d8a295e6eab90f2082eb554785d1ed1b86af9be7480bc82759d3870a13a3cdcc2a756c8da8e68b8f2082ee6ae2f5286312003c727c4f247882ef288a3388a3939829cb635ac4d2d91e20ba866f9683a42a13afaee38754a4a2d91e20bbdd854dfa0ce3a7cd55d73a491e20ba0f419a4178d56b5f31648e4c70acc5e7f4ecbc820bb11)
    (by decide +kernel)

end CompactNopert231

end
