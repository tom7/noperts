module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 159 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x33b9ab8ba9403565903a66f0ba86438db2dc740bd2374ad1141aa9b86974d62990998c2ead80bf8abbca9b9960cd237618cb0f31cec1b21e355893aee1d4343efda01c6f501d8dcd3a8d972cd0aa66303b076e6e821e54029237618b3e72275290413d2074ec87cda414d2abd23b445acda38ac003f616a40fcbdc104f5bcf4733d6585ec52456c2989c692f40ad2ab4bd79b12b4fb0a15a46ec6ae1a9cf94a99c9565ce7a6d6393d20753a8bea60bea9171485d8d89c49f0bb20827b52eb118db6c9f9906f505d694d6ddd840cd2abc3a343ec1a66f0bb01a9b5dedcd33885d6d3cb2d0ce8321c1adca99bc619585ce037162b2033f01c6f485d8e2d5e4e732e35d1440a352420959982cb250fe99709b30afe01c6f48812a8ed5872627a5577a6745f634bc6274a76ad6b67430ad2375c69768063a1817381d2ca5880a6a480794e2b496d719a35afe9658164f495d42eb7f40cc433b501bd774c99ca20963efa199632ea6af333b01a645f69a14c5665ab772db0dda67158c36c6cb8bea69785488b9ddd98179170f694201c127a9d633a135805dc02514690b2eccd587c9490ca826241646acd8c6918558d0)
    (by decide +kernel)

theorem part_2_0_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 0, 8192, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf1d483ee0ed3ad1d973895d324cd0607d56994b28add92a304c582c91efc81baff6830a58b56eb9879d57edd38bce576433eab7f31c66b33ae50)
    (by decide +kernel)

theorem part_2_0_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 0, 8192, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3883656ed5fdfac067348275a7e1b1ec18cd9a27795cd39052ba8de4add6de6cc7ece3904eb93a9e95e5a38e4553520b48bc6fd98f8d4a1db11cd38e56e699bb7ce1b586f31cbd62b9a41cae0e5b903f656fa95cd33a53738935b496878b09a45c42c62c3f1ab309fd395ed52dcd39056b65b2cbefeede6a4734ee92894c2ce0cd8ed22afe7552b4759e8d5948ec691d56be90c211cb3bac036b57af8c43b8a475b948d903d9d2a9dd5fa18b2dcd2925735cec36b8aa989a0c4da14bbe5c204cc7c19ae398b2b9750ff26e395561832b8d617d7a6a1444d0c97972c1c674b23ded1c252921a0e3bb8e523d36cd5ce2b8c523a0a3c6cd9fc1f7cd9cdbdbd9d0698b2b9dc2bdce2990d3839d2e04c702c939)
    (by decide +kernel)

end CompactNopert231

end
