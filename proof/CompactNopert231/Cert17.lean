module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 17 of 113

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c261e7d085f18aa38b4c27502f026764cd1695b65a3184ce5a9707b63145a934ab82f134c15541026130f3c3548bbf21866e2bb308dba6f4855685f31162f55bc38d7747942977719a83a6eda44f723a450baeaf715304619b92ec57ba459b95a9247b39a44af8d8cd2256da7ed0ae9460cd0a92f4da820cd2aa8e25d6fdeced9937354542f728d2fc89668462aea93160bd4575a8230984c3cee774f2678b92f56d055e676c2b44345c575c016d54803c14f8a6fd0980f85abee351625ac1d10b8bdc628758204c261e772ca783345eac4cd72ecf9b50b38a5dadbc676527a4ae99717c58ca38ad25753a5ddcc574b6f0e791a76771aeabd4c90c5ea34b00fe37e04def914bd4af8a4a195c7c0962f5717eb6cb9a079482fb95338bcb2b50468261f0f3b36a8458b54646d3c4258b952d05eae8c28f42c5a676390522ce2a98204c3e1e786916667e9bc786690ab02585f0d10522a866a439e8d8bd3ed28ae167a05e92b9f87ca2d5322cdcac0d4741a66556010b1b16678e0a0608e541edd137a872c07e7b45a14eb2a89bc2ec8692266a6ee2aa6c9acd2f705d5046130f879e016c9a29d4d172b7091bd4a2b495d420443e1e7cda763b247215d42f495cff23405731c2caa62b53b08cbc97220bd4afb5451c5b9866b4baa08d1)
    (by decide +kernel)

theorem part_0_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x9d12e26cec971354063b03342c167570a9b28ac2ab53a9192e2d561f64a0f80a6878b56f4f5ca016c137482ceac33c1c9c56755a011180b4)
    (by decide +kernel)

theorem part_0_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_0_0_85 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18e2cde6169d5d0af08ed0aade6f2bd54b668d3904e917b5b9b4e4551309a1f74da7101d078e2d1075bed9c0d12d13a70a44903e900d3ab28f0f5004dcca2db2cb9c360ed79c409534131a0b4)
    (by decide +kernel)

theorem part_0_0_86 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7709aa269ba33760c26ce74a89ee0bb536c1ec62cd902b5e30ba6ad6320bdaa9c2395cf82e1a76d0c27b48ed0c975c2e28efaa17b44e9f24b78151b8209ed0bad6ab4d5c2a12c46a17b44ed2de57c2d90d06a07b44e962def306d1055802abbe9346880ae6d25d1ada154b)
    (by decide +kernel)

theorem part_0_0_87 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 12288, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x28f251cd53a6816a84efe22f28ebf5d04d501d1a4897c88e7f0f289aa0bb650ad3233707a6ac74d57b3ce26b140950)
    (by decide +kernel)

theorem part_0_0_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 18432, 16384, 24576, 16384, 17408, 12288, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2024479b8885e6e26bd4991e15634f37534aa6f120aceb2d3bd4f21ed20c32c8dde6302a845f87ca4d7639390bda375fa10adbd4991e30bbfe1fc2ace99b30000135ca485e81bb8cf3508ae617a06e8ed33ca5eb7679148f185d8bd4487a45d037250bd0375ea152831f1ca2635cc385e41bad6d3926b6db8ad2d9e4185d859f57b9c9a5a4a39d8fa0dc7a6e4c97b4830cb1ccad0bedd06f0abaaa7bd3469314285e41bb1aa454e29eb50bc8ad9c185e6aa6f294ba4ccf1d1678c417794a289f798d6a513d4174447cf18397ab5cbc61822b3d431065e5382675b4f77d44f505d0651d9bcf1adbd93065ddea105dc5cacc62a4b5655ea105d238d0211fa322d05ddb1c2f209d8acd5856e4fa68f5082ee0c27b33112bd8a17a84e87f2b1d9ba5b340bc8375eb6c2dc417c21579041759bbaec1bc4155c4719794d7f0c4f505d9ce5a2465a56b99287ecf67a8620cbe854ec9f4627a82ea8e80eb203c2ae103a0ca52739838b0030a75da0bc4077a09731b1940f12a74a9aeec413c2acba3b5f847e7c42690c703d4276ca749ee438a807a84e83cdcd16c80f509d75d73d94edc40c3d984f501dcaa566ac4b1201ea13a495c85dd90ae11e2081d8aeab9d41c3330d87b01ea13b5bef4b42098a54b38101e31e828fd9f7b8579d0ea88f68dda1111e698e6d4427ef988f72b29396733b944f22abe8255cc12b0817b46ec6ef23a2e8d011f99ebed9cc93d6cbb2f8fd1b2f690620db35205c7470954e539415d12cdc9d299254f6906196291a057a1cdc970e04dba5fcf4fa62b97b4820ca686a082279af2dd66d075564231dd7a6ea366ded20c32cd03cf55416eb2cdd1abda41065336a43eb33ba6817904ea7015ebadb44cd6dfcb01c6730a9ed105dd5757830bc4a8c0cbe526d287e91d24a3bcd92c46eb475a13da30cb1c76812f62004deace559ca494469a1547d3da4106551ba110f1ba6321e202accc55d46f94d4248ef9c7a9b94713d4104bca26d4605095327b86bb2fd747a8417749655e5a09e671c9a176fe19f2665dc4f6a820b4f2ac2323b181eb13a63)
    (by decide +kernel)

theorem part_0_0_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 12288, 16384, 14336, 15360⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x492cc4191ed5775462e89bd8e7e09d98b3691c4f73432bd205ec27aa16bc6cc47b44ef2446613402c34d3613da175ac56b8538e30bda274e60a0aae6fc11ed105d74ef9068fa617b44eb)
    (by decide +kernel)

theorem part_0_0_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 12288, 14336, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x143af50f137bb0af8dca27b541978c861891ae8817a84ed87345e203542748)
    (by decide +kernel)

theorem part_0_0_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 14336, 15360, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x194573c664f343ca9d6dd2a2eea1017b542976b8d9ab5f2c827a82ee5506e288278552ebf89e20aaa0b465d29f7d43d3563b004a5c703daa14b89461b30145868b002542c07b542961)
    (by decide +kernel)

theorem part_0_0_92 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 20480, 16384, 17408, 15360, 16384, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8157382db47a01ed0bbc520bcd03ec8d11a5bacafaceaf105547a4e637882a98aa0634f837904176053a0bcc11e20abecfc68cf5d9f673d82f509d18d1b84eed7b69ce180f105d20b1688d2bafec059f51e9cb5b9bc3c4103a2c92da1ea21ee02f78dc4f081d06675b2979cdfdc57a84177ea959ab3f56827a82e871902f876f91abf72faef6882e8bb2731bc415445e5d30c48d7640bd427611bfb7652f9d03603b8c8a65a5dd1add69ed50832c7044ac2af37b31e2569d4da211f9f1559c9dc0f509d88a0364118f12a442747b7b1cceb6a27b14e93c889a6c0b59c535388f4ad679041749d971a2acde2081d622)
    (by decide +kernel)

theorem part_0_0_93 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 24576, 16384, 16896, 15360, 15872, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7bd656315fba3da20bb801b5c65888f79e3b84634fa57cbab60b417a862947de675a6826915ebd157dcb1631735e373ade5af105d90a7235b84af6aa98d08d6fc5c7564f1eb81b7b4620cb31a86f1203e678a8309ed0ba44)
    (by decide +kernel)

theorem part_0_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16896, 15872, 16384, 15360, 15872⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4f5f8abff2b482572123cdc056d7b108f12aa8abbdc540bdaacd512dbab2755691d2ef398c6e734d4bda410658501fc28ba5dcd8ccf6882eb5c3b250799f040bda274e6848ed32a8ea4a17904e883401fcd3c2d2566f165396891e87b4820cb38fb09e40e7e87488322c8400505e413a98)
    (by decide +kernel)

theorem part_0_0_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16640, 15872, 16128, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf3757930bc4af61eb41cc05531e7d3bb5e20bb1d69764de30ab361a2dca05e357ae74a9b8ea1286dd9665027902ec533f89e20aa6460d7e1c142f12a20)
    (by decide +kernel)

theorem part_0_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16640, 16128, 16384, 15872, 16128⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1ed0a09a6d4f0423cd5f9b1da2457902ab5dc27167e1a848777b65a77a9e43da4106574bb5f622a67aaeb9b0db19ab4f2082e8508b7dd3e2db5366399295a5c5aaaf631e7729b78f6904195c2c03f355e4e98bab331e7d3bbda410652f5daa59dad0c6a7186baacf69041965c6cfb6689900dbfe6ff53d1d1f9c3e4f9cc43f085e89ed20654e1ec057d6ca324d1c03cce0c0ad4e6564e9ed20832918070291e6afcd8230031b56af2082eafd5a93cf358d2af2082ececc2cf6686ed9d48f185d18d0c1754a4aa76b982f209d3dbbcb9548a279154f54667a895271150bc82748)
    (by decide +kernel)

end CompactNopert231

end
