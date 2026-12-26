module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 254 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_132 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf75afb149af8f5a81ed2b4f2c621307879cce9853b79d14b336110ea82505c703aa79b0a61b56147868cf6ece57652653146d55bdd9935e0835d03de006fddab6240f72ce50e5eb6771b6f6d7b2b2600ee4ec00aa52c943da72862e973b719f9ad18c2f69dd71fd391cc2d5a5d37cc3ca2780308d785529ed2e78bcde68a85ab533c06745c6adc29efa21e2d0b3c02706de0bd50657b2a78b56cf70568c26170f29578478b554ec5ab473a6a40b56a6b88fa11f3865e878b52fce313377e23036340aa89c2d707d68c4)
    (by decide +kernel)

theorem part_2_2_133 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x18496d86d39550683c3cdb825b136e26859bdaec2ae236ae9b4e62babc457686d2f42b9a675467492bd50ae6ab1e2a9a6b9c6f8f81a8180cd79cc59635e6d4966d39550684c3cde562f6a98cb383dd3e8c5732b4cace70fa20e1c11cf315d52d57379242bdaaaaa1142a45152b336cbcef0f09b388b50086c1e7316d8d380eca99f185eba423da56984fb0866636469c4ab2dd4f386b53b44ac6a37a9cac323da57566b878eb1df251b5dda40201f1b201caf69c81b5aae1036a857b558a9b9da896ab6f198485409e77b4a40cae25d549a679278cac8c07b44ec7bb13b4493499a7d3233dc0b49daeb794d82f69cd2a595c73078de04076c17b56ec65ddd8fd8936f02e51492906f9214cdd9d963688f69cb1f7359a02546aacda05d400bcd27aeac057530c69ed20832cd12a601938f5e9f6e480434c50baf69856f291fbe3d0d7296f92a010f69481962b67509a712a517fca6169d553139f269c2adaafab60e2451ab305d4a5c134fbca17b558c92e04)
    (by decide +kernel)

theorem part_2_2_134 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

theorem part_2_3_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨0, 16384, 0, 16384, 0, 16384, 0, 16384, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x342b50ee9f4906d485d9872776ab07ea1919fbeb66451eed276cca3106d6c3da905a35c12e4e5c30b0bf18d2556bd63db6965cb705f9789f739a305ead9af1af7a6367da533734a30eafedc4b272a31af4119dbd9acd59c928ddbdb563d050600b50aa72c9c97e394e731c098f05939c8aa0bd63197d3716ebba64cda51cd23673c2b8c787a3bd243532e4ad35cb8f54c9a928e5dc688991d0574098d05946e1c388c402a68fdf33bafd84e615d72e4c076b0d5ede8369caf491f270d1ace0f2bcd4139a57c4f8c131c0b272e23098c0593971ad7a1262256225a9abb16506a6d15f5026a82fc8d9cd8edac6d38979cbe4e5de7523dd18c11b1585d8f5d9924615e01b2098f05935d66de39c351aa105f9c6ce58cf320b4ebc75c8263c164dcb970c37a1054355eba9def7b5e816ad2eb72c47a905235c5ef9ca711817b694f6de8a6ac4e84c702c9cb85dbe9e4da2d319c7309a409ed3bf172bce5cb88c2630164e5c4)
    (by decide +kernel)

end CompactNopert231

end
