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
    0x3bf3b40343968e25db4346023bb9ed1065757ad2939179778168aaa4736ecf5a7734e5106d45a086f5906125e61a95cd258995f5eb34dcb1c2e80d90adae39041b5b636aea75d99ba2775cbdc5734e5106d470e0eb2d74968d3882efbad84d3895f551ea762ab38a1a712b1bbeb83bf81b5ae630f571c956d32e7bb11d3452d71c820db80e310cb4c832520f6ed3904ebb6ca026faa295180ce3904e92f09fca6d289511bf8643596a15a313ad3d82e13836d6056946274c7b52c5d3a2d59a712a6fdb266269d5f90369cd6e00bcb71256488ef18ed209d20514b4f6e7cc9c4d3ab9505761e2ec469ca274442f48769a9b99dc04dc1bab052995e5bbbbb5c728a584f4e7beb6944d3aa5287ebeafe88e469d56c9718c9253b88ac6e715306571d5853dc76d3369c2ac81f17a75871e9b4be433b3b9a72bb1b759a733dbee2a39f239820baf9c2d68bf1247144175edeede2f0dc5105d29db9966cec298ef2057a8d99ae20c52965bd1e95e5f562d660aea795cd29062b4b719cb4c9767169f9e45734e50ca887bf2f200e678d59c1cedbd6e9ed751e80390e9b4820da5c42de00651ed475ea8ea1fcff165c5cb8f57d96b8a4106d6e2c19535eca46b8a274fd105641cd311b3289d77d7c06429b9a9dd6a3f9b569bd62cdc918ad93d3a04c582c9db2db716b99c5c5139a5740a3816444)
    (by decide +kernel)

theorem part_2_3_78 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x43ed64148d5daa0d26902f4aa6cbaa726268704e0305ed53af4cf11c617b55a5cc5e56050bdcac2f38cd20bdaab045dc185a25596f30fb65bb6d6ea85a93bb01c6ed75f8368c2ab4ee8fb8cdce6968c2eca139c185ed5766fd26882a9caa9d35232ddc0a0c19b52ec7b37e934615c59b22338dd20bd2af759c419a560eb8f6b4ada12ab25ea19a4aecc91b960e20c332ab14db12e8166ab9477dfb26722bb0027391fa9840de5baa819b52e9d2aa0321b3dd53a4c19b4ae93234db46be8c9a2692ab06bbd184c582c9f6bae71257d68998c2eead9c419255ea33c82e52e21763ab37cf4d3a5ab03c1a61b64a493cbcc8ba3a67271461d6da19fcc2e4ab3adef76758db5acaeef0b8e87b820ee99c9cd2db765cba576d7f3ae27e1580b9257e52fa19a53026de2ec40cd237c77eb26e6abb24986695c6b8c826381658641c87dece75dc899b461974a638ee42cdaab8b0537a816a556865e1a0650b44a998cecea659a57023e4131c0b28131c0b2644)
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
