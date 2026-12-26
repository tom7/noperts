module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 32 of 113

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_219 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22720, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcf03a36601582f6abbe07e3b4e4335e1577c0fc769c866bc2ae22179af929e5584befa614996d185551dfe2be133f62cbc234eb7b327b790617588746ea0d3a9b429bd3d6909372de4185d1e42e0b4d41bfaa815563691595b3c4e59e4bb84f8cc21af55474b0e5eb5e20bae54227cc2f12ad234a491ad306d692cfd42304c89ed0bb01df03f1da7219af0ab0aeec0b00a17b55cf03a22a1199af0ab055b4c5a066d558674caa3d3e9b5e9ed3ba8f933ade4185d580e6479b3d61c1503a9846bdb5b3264923c6175f18525163e729adbb2cca06f205d650790263b7550bc8ab7b5c4b50943dcd3ab3ac752f20c2eaabea5cc7632d6f9d7659c12f20c2eb2d37499f3cbc8ec465bda1557cb66eb092a1adeab12b29d523ade4185d44f1c0701c18d44666368b0f20c2ec66ae296882ada702d07d5bb3ca557e3c830ba3345a3c352f13b57b7e4d017906eb5b531ae1736f7e38e9f2781bc81762fcd8ecf1abc815588d22a14edb4a713da4136979061774c1ff6d4d96d44d16072f17dd0de40ba61d50096772638c61f8771a90bc83757fb2aba51ad554b53d270f20c2eaa3e1762e2fa9ac6cf53a1e4185d68e98f0cb5ed7de0e6a3c8e06f205d8c94cac52654a8dd1a3aa9b284ca41c7906174291fd77b8ce314bbc6a2df997a79061774c7865af6bef07351e47037902ec092f9244dd8a899b1e8dde4185d7c5958b0acf77beea737129c85e41bb0af562dd15a746d1511805737a34478c2eb21d44f18ef0721461379126225d3c830bbfc2f9dfb6d654c6e8d011fc8de40ba8db26b52356bddabb5eb7536a9e4185d4bd865b01da618d95b5d969914f20c2e9e28a4a2c7ce53532d698405e41bad3914cc971b45dd9bb930c612f20c2eed447912d7955b730e7e84482a1bc8174f3d65982696166d9fc2282979061741e7acb304d2c2cdb3f845052f20c2eed521135ed59cce8a148606f205d07a0cd20bc6ab4be81ea4755229ad739cc3c830bb113f76e7109056d7f67f08a0a5e4185d9d066905e357b02c858756a921a66dc2f20dd8d43a970eb1244199bcd234452478c2ec3e8d8a2eaced1d45111e9f217906eed521135ed59cce8a148606f205d375dd16391dc546648659c82a38b7906174b398950ead38141ab93d2b12f20c2e8e833482f1aafd63d6615aee07b1c4a925191bc8176287140259dc98e318821dc6a42f20ddc5d297059475a5565a4f64e48f185dcc28b9bc373b032f58ccad627437902e9d31e196bdafbc1cd4791c0de40bb330a2c6eedcec14be628e965c505e41bb98517b78624e925bb1995ac5288f185d27f7b836c68b3c7459e4185d8330a2f6f0c49d24b76332b58a511e30ba19e618a10a31b54ae6fb59257d3c830bad1e833482f1aaf6a1ac632b0dc049471f4ce4bd11e30baa9f1765cbf4ec79f4eef20c2eb888)
    (by decide +kernel)

theorem part_0_0_220 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22720, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f36ea13cf740b46ad2a4bb65e34c77007cc2202f68dd6c6dac2696ef98116a5dcdb44c90f63c830ba44)
    (by decide +kernel)

theorem part_0_0_221 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22720, 22784, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19e0746cc02b05ed54296ab93468c2ae881d1b300ac17b556991607647ebcd5ed185dd680f23fa38e76bc2ac8afead4817b55574ef4b6c43968fb513f3ae03bab7906174f1d3d8a2555b525a6bd67997906176204425a9e1683bd4b7c5ac47439e06585e41bbad01e47f471ced7855eba29a66a58770ea225629df540b23c61744255e6878caa2b1086dde02f20ddf566b23023666adf9c1d5494f4478c2e93be4af41aa68bf307aad512f20c2e9bf9d11edbb34c97ce58fc05e41bad14534d729146866f6aaea9ce5e4185d8bfb558aae386d77338ef20c2eb462c23af341b48ae611e5b16307d7fbee2f7b95c7bd85e41ba62aff877cd07597bd84e79991888ab6bc41758)
    (by decide +kernel)

theorem part_0_0_222 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22656, 22784, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x440bb356817b55)
    (by decide +kernel)

theorem part_0_0_223 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22656, 22784, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6781d1b300ac17b55)
    (by decide +kernel)

theorem part_0_0_224 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22784, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x440bb356817b55)
    (by decide +kernel)

theorem part_0_0_225 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22784, 16448, 16512, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x21123cd)
    (by decide +kernel)

theorem part_0_0_226 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22528, 22784, 16384, 16512, 16256, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6381bdc3114c17b55)
    (by decide +kernel)

theorem part_0_0_227 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20096, 20224, 22528, 22784, 16384, 16512, 16256, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xec09506f6855)
    (by decide +kernel)

theorem part_0_0_228 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20224, 20480, 22528, 22784, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb1688d)
    (by decide +kernel)

theorem part_0_0_229 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20480, 22784, 23040, 16384, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe6b600634b14ef6855)
    (by decide +kernel)

theorem part_0_0_230 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23040, 23552, 16384, 16512, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd4284d30bc6abd7ded8d9550ee2d5e7a8f8695cd29b196b29a663da418658113fbdfc6c92caed2712bad5498d35fedab35dc7b4830ca1f0bde6ecc8f2e529366c4e8d34abe33d69ed20c32d91b0a425d642b37c9b85e41ba14)
    (by decide +kernel)

theorem part_0_0_231 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23040, 23552, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x36082d36080c07984acf865b0b9e716d3166b2651915759e52bcdc7bd33492e9cf9b4830db0425fbd3f21255fa65cef739d97d6dc89db90583997dbcf69061948d34b486f22aaf1790df78019a76e2ba176e490405e41bba16dab83cd3b1a85e41ba35054ed1dc675424311e30bb1c665a43791542177016c46a04ac023cd8173fa5fb2760e5fbb7888eae35c833e308b412c7b4830cac1d5d4d94ea8cba28521879061763c3eeeb4d06f22a8684991e6adddaa372b76ccaf20c2eb8cc9888f1aa81)
    (by decide +kernel)

theorem part_0_0_232 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23040, 23296, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x89b7dbd93159e40ab00c9387835305e4578a6c89aa2e8e556371cd017906e993cc33a602eed03497dcf92f20c2eafd2353649bc830baca074cd63b315b0d9b54d21e4185d07f7b954de537b1319e4185d893f6a0819cf5b7a0b3c830bae0161f0f1ee60bc8a9b1c0b32512d4ce341835032f20c2e9c5b8b304cacecdb3f845052f20c2e8cc75b2eb4f193a8ec17906ec497d416bd4ae712bc830bacf163e513d63d96724e6a8b489a1bc8174e371907559959b1e8dde4185d20ebc87226daf2f6cdaa690f20c2ec5d858c4a2db2cbb4cdae478c2eb)
    (by decide +kernel)

theorem part_0_0_233 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23040, 23296, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30af7c72f9a63b6bbc22b017b44eea1426985e356be683bb9ae75575ce639037902ed99105bfe569adb8c8b85e41baa0)
    (by decide +kernel)

theorem part_0_0_234 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23040, 23296, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x415ba4b2f2b50257424c8f35ee9f2dc7978f1664b55f9bf64b1c629e64e2ded20c32b378bc86aafb5d2b37ca36d9ccbbc830baf4d2d21bc8aae582a44949d964d589c092a42f20ddd34b486f22a88)
    (by decide +kernel)

theorem part_0_0_235 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23040, 23168, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb080be746d3a70bdaaaee765dcd8ecf205580649c3c1a982f22a6473cd39e6c5b54d6dc537cbc830bb9701c2d8c628e17b55c624e1cbfab3b58ee777405e41ba0fac4bc5c94e3ae0a7ad5b87217906e8cb80e16c631470bdaae2e95c36c0d50ed316e6bb7217906e8f564f22e2726a6e11c4d4493f4478c2e83d716b3970e39138aa529823c61762eb8b974b5d44e5874a7440de40bae0161f0f1ee60bc8ab2f25488b44bc2e6a3c8e1e4185deba2f78a95226c071d726a53925b23c6177ae7faa312ff253eb08d1017906ec45cbae3352fcba59db43c073fa9e4185d1d74615152a157cae28a2ed76e39617906ea0fb310339ecf1d167906175983a4cd2eae59ed1c0d021e4185d07d4418d174dcd5dbe4dc2f20dd8b2e4b433371341743ef15017906eb270746eba8cdacaed8daf354bc830ba5bf9ba914d09bb43074187906174c4fe37ef3ded0d59e06c116c5702cd36a15dee75f8f6906195880587c3c7b982f22b136fb7b262b3c81574c84882dac4e975ce639037902ee00a1432c7d2aeeb24e83bd217906ee2e9ac38c3d3eed30ce5bb7217906e82a582ecc2e71ee74722ef20c2ec59868bac9751edf3f0ae37902ebebccd8ad49bc1c57269692a46f205d1136fb7b262b3c815493fdcd8987d55898d591f2ce942de4185dcc396c5bb578759e8f71bc81762cc6d7307321c5088c478c2eb4bf116e514669bb6fab49665e4185d074c626b2b6ecef62ba239017906ec5eb192ed75a39ea8db52d80bc83758)
    (by decide +kernel)

end CompactNopert231

end
