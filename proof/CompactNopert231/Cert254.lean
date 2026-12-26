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
    0x3dd6bec526be3d6a07b4ad3cb1884c1e1e733a614ede7452ccd8443aa094171c0ea9e6c2986d5851e1a33dbb395d94994c51b556f7664d7820d740f7801bf76ad8903dcb394397ad9dc6dbdb5ecac9803b93b002a94b250f69ca18ba5cedc67e6b4630bda775c7f4e4730b56974df30f289e00c235e154a7b4b9e2f379a2a16ad4cf019d171ab70a7be8878b42cf009c1b782f54195eca9e2d5b3dc15a30985c3cb3698e678b554ec5ab473a6a40b56a6b88fa11f3865e878b52fce313377e23036340aa89c2d707d68c4)
    (by decide +kernel)

theorem part_2_2_133 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x18496d86d39550683c3cdb825b136e26859bdaec2ae236ae9b4e62babc457686d2f42b9a675467492bd50ae6ab1e2a9a6b9c6f8f81a8180cd79cc59635e6d4966d39550684c3cde562f6a98cb383dd3e8c5732b4cace70fa20e1c11cf315d52d57379242bdaaaaa1142a45152b336cbcef0f09b388b50086c1e7316d8d380eca99f185eba423da56984fb0866636469c4ab8248cf6d35139aac6a37a9cac323da57566b878eb1df251b5dda40201f1b201caf69c81b5aae1036a857b558a9b9da896ab6f198485409e77b4a40cae256d1486a592089f5e1513da50cb1eec4ed124c5734fa6467b81693b5d6f29b05ed39a54b2b8e60f1bc080ed82f6add8cbbbb1fb126de05ca292520df24299bb3b2c6d11ed3963ee6b3404a8d559b40ba80179a4f5d580aea618d3da410658c743000156bf23094ce67342ebda615bca47ef8f435ca5be4a8043da520658ad2c44f6aa517fca6169d553139f269c2adaafab60e2451ab305d4a5c134fbca17b558c92e04)
    (by decide +kernel)

theorem part_2_2_134 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

theorem part_2_3_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨0, 16384, 0, 16384, 0, 16384, 0, 16384, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xd0ad43ba7d241b5217661c9ddaac1fa86467efad99147bb49db328c41b5b0f6a4168d704b93970c2c2fc634955af58f6da5972dc17e5e27dce68c17ab66bc6bde98d9f694cdcd28c3abfb712c9ca8c6bd04676f66b356724a376f6d58f4141802d42a9cb2725f8e539cc70263c164e722a82f58c65f4dc5baee99336947348d9cf0ae31e1e8ef490d4cb92b4d72e3d5326a4a39771a22647415d026341651b870e23100a9a3f7cceebf61398575cb9301dac357b7a0da72bd247c9c346b383caf3504e695f13e304c702c9cb88c2630164e5c6b5e84988958896a6aec5941a9b457d409aa0bf2367363b6b1b4e25e72f939779d48f7463046c561763d766491857806c8263c164d759b78e70d46a8417e71b399da10b56bc15c8263c164dcb970c37a1054355eba9def7b5e816ad2eb72c47a905235c5ef9ca711817b694f6de8a6ac4e84c702c9cb85dbe9e4da2d319c7309a409ed3bf172bce5cb88c2630164e5c4)
    (by decide +kernel)

end CompactNopert231

end
