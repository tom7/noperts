module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 195 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_169 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x66e7b5c6831b4e476eb608d4595c0456948375ad9d63ce8569d55770ba26d28d5796d09a30aa571b760da30ab3fc2369554c402aa4feb5db90186d485d73bd691c430b5237550b041a4d7484a134b46aaf493c26c622bd4c106e42a8ba3f2398dc85516c630d5daee6798534da57536de22cdaac098505944d6bde08369529cb9a87bc482d3aaf2da134e154b8124e208168d5817589bc2d4e579d6fcab43b77b5030cb3782f68555b0dac391e30aa63b9166410dd29d3f9f3a0309ed40654dae15541b4e54a01b26aac620e92d1a7209d2e9dad41570a34e413ae776f26273152c2614164d4)
    (by decide +kernel)

theorem part_2_0_170 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1ce9974e40356ab8f09ce1964516d081d01033b49c8ee5c8cc079c2d4f3564f0c8bdf3a3a08b8b82eba39634cc1c5ab0b522671eb83dd03f60808b56eb00e4f635ac102d595d39a733cbc17b102ae2d03ac37f5b082d595d31ba52013ebc231efdb1dab395d2f8fe436acaaaa7839d30c5eae1af6b1be215052f947d6d89a70aad8952c6d385499be458)
    (by decide +kernel)

theorem part_2_0_171 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x79a430cdece423dc7752ce64eded1c171ed74c96c3380ce7b4c525a8b1c328442b8eab8b0138867bff57b88ead34e063299bcf12b83247b9a71db0ed42259bd9e859b8ceb01bcca6c2f57b8abdbbac6cb8043a6d3125892bdd18d06d998ae960f537d1c9996d5cd311d25896fb5c5238aac770ed6369cca989a9ac966ce7ba6fa6c03ba662b9331bce113a3b12d5b98b98d0715d89136c8dc4afab5155740df00e69c1c5958a1f6c77db865534e0e75243ac29c0b9a1f8bed2e644953942743ed8259a7073658ab4ab63c084992967073b168d970f69c7ad534e0d7514bf98db332b0b098905920d4ca5f3177205ed2badc8f5002e7541478de06e95fcbbc012e81ca1952ad99366a5ec40ad79c2ead691ef2b52dc0ad5982ea2de14a42a75d5a4f73ab80c7734a495702d58da722adc5839fb654c85834eea55c3acb6ab6a34e503aae5fcc6d3955519ab8dd60558e983b48a96e700b4658b9573667f6a432c5ab74bb6a13f064be13535cc9cb7258bdaebc1d56868569d52d4)
    (by decide +kernel)

theorem part_2_0_172 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x23306427853902f691d0650a3c2cc7a15ed0ba46c92dd69f9084734eea63a1eb61995ed3ba57c52b800eedfa4173d67fb32b2ce5a62a1b3e3801447b9a70db1b492f0838a4f9fc56b31351a51d88f73565aa008c68d91ae2ed59817b00e5734cd4cf5636877b32b9a9429a04c282c9a79e709ab0aad678905a755b34e70d83188d3942ea6e9d0a9189ceaeab62b2b51f7cb67dad4fb8d47b4e5742614164d4)
    (by decide +kernel)

theorem part_2_0_173 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

end CompactNopert231

end
