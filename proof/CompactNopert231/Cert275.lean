module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 275 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_77 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3bf3b40343968e25db4346023bb9ed1065757ad2939179778168aaa4736ecf5a7734e5106d45a086f5906125e61a95cd258995f5eb34dcb1c2e80d90adae39041b5b636aea75d99ba2775cbdc5734e5106d470e0eb2d74968d3882efbad84d3895f551ea762ab38a1a712b1bbeb83bf81b5ae630f571c956d32e7bb11d3452d71c820db80e310cb4c832520f6ed3904ebb6ca026faa295180ce3904e92f09fca6d289511bf8643596a15a313ad3d82e13836d6056946274c7b52c5d3a2d59a712a6fdb266269d537d33b4d6e00bcb71256488ef18ed209d20514b4f6e7cc9c4d3ab8501761e2ec469ca274442f48769a9b99dc04dc1bab052995e5bbbbb5c728a584f4e7beb6944d3aa5287ebeafe88e469d5c4f6bd9d1c722b1b9c54c195c75614f71db4cda70ab207c5e9d61c7a6d2f90cecee69caec6dd669ccf6fb8a8e7c8e6082ebe70b5a2fc491c5105d5797de451a412a53b732cd9d8531de40af51b335c418a52cb7a3d2bcbeac5acc15d4f2b9a520c5696e3396992ece2d3f3c8ae69ca19510ee87700f30510e2eeb54f44ded13888ed724a20da5c42de00651ed475ea8ea1fcff165c5cb8f57d96b8a4106d6e2c19535eca46b8a274fd105641cd311b3289d77d7c06429b9a9dd6a3f9b569bd62cdc918ad93d3a04c582c9db2db716b99c5c5139a5740a3816444)
    (by decide +kernel)

theorem part_2_3_78 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x21f6b20a46aed506934817a55365d539313438270182f6a9d7a6788e30bdaac9f0aab516690337b5d85e719a417b55608bb830b44ab2de61f6cb76dadd50b52776038ddaebf06d185569dd1f719b9cd2d185d94273830bdaaecdfa4d105539553a6a465bb81418336a5d8f66fd268c2b8b3644671ba417a55eeb388334ac1d71ed695b425564bd433495d992372c1c4186655629b625d02cd5728efbf64ce4576004e723cc3eec1ab1798b36a42ee6abc0392b4a3248e4b866d4baee9a238725fa3bb7199cbf115daf40c32a3234db46be8c9a2692ab06bbd184c582c9f6bae71257d68998c2eead9c419255ea33c82e52e21763ab37cf4d3a5ab03c1a61b64a493cbcc8ba3a67271461d6da19fcc2e4ab3adef76758db5acaeef0b8e87b820ee99c9cd2db765cba576d7f3ae27e1580b9257e52fa19a53026de2ec40cd237c77eb26e6abb24986695c6b8c826381658641c87dece75dc899b461974a638ee42cdaab8b0537a816a556865e1a0650b44a998cecea659a57023e4131c0b28131c0b2644)
    (by decide +kernel)

theorem part_2_3_79 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_80 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
