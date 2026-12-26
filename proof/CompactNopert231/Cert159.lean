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

theorem part_2_0_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x153b40a3b20dba9fb286203b2aeb00eca5290ad580d56adb595500e36292105a64f83dd1a1ec8162d2ed1440e353b4eaace0d2a60b18652df97e20eda93d801955ff1f665eb5de42f62872d71bd8d20b56975a9b9a80d7518060795556e35b75458314b635f01ea83001b4db6e38b4eeb93e63dc0d25ad789d9df62cb8246197df372d15d8287193060b3bb1bb543436a9b5ea0bb8cccb8616ad569e12f675a8a7539db014313ac4c58b6c60498aed84a481d4e404d948fd9f64154f866c05246194e2733a18523562a2a02a5aa0121a4799709b1d3060c32c75b9b30e879f7542b48dd4d7dbba0d4202b555300c6a173663dccfea40ae28a92394d36d023a7e2b76ac61b12176895da85e15e9a51c52174b8f5cc5aad204599a18e366deab8653d89106dc45c80441cf7c9314070b149769e245a5b4c2c525d66b8dec5905ab4bb41a231da054954b4b72ce43ca858056d9f00880e9bacb8cc8602f6b143b639d36b105ed5bad2c72b9b6b1a5630bb9e504cec18af1394baa783521967d9de00c116c7cdcb9fdd793c12174459f5d33102b4aa98)
    (by decide +kernel)

theorem part_2_0_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x19dcd5c5d4a01ab2c81d33785d4321c6d96e3a05e91ba5688a0d54dc34ba6b14c84cc61756c05fc55de54dccb06691bb0c658798e760d90f1aac49d770ea1a1f7ed00e37a80ec6e69d46cb96685533181d83b737410f2a01491bb0c652b67720c0c8544f625d3b2dd4f1654cc2abd23b445acda38ac003f616a40fcbdc104f5bcf4733d6585ec52456c2989c692f40ad2ab4bd79b12b4fb0a15a46ec6ae1a9cf94a99c9565ce7a6d6393d20753a8bea60bea9171485d8d89c49f0bb20827b52eb0f8e36f06b502f50dd694d6ddd840cd2abc3a343ec1a66f0bb01a9b5dedcd33885d6d3cb2d0ce8321c1adca99bc619585ce037162b2033f01c6f485d8e2d5e4e732e35d1440a352420959982cb250fe99709b30afe01c6f48812a8ed5872627a5577a6745f634bc6274a76ad6b67430ad2375c66758060a4817181dcd35380aba980794e2b496d719a35afe9658164f495d42eb7f40cc433b501bd774c99ca20963efa199632ea6af333b01a645f69a14c5665ab772db0dda67158c36c6cb8bea69785488b9ddd98179170f694201c127a9d633a135805dc02514690b2eccd587c9490ca82624165916ace6148d58d0)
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
    0xf1d483ee0ed3ad1d973895d324cd0607d56994b28add92a304c582c91efc81baff6830a58b56eb986dd57fea38ace576433eab7f31c66b33ae50)
    (by decide +kernel)

end CompactNopert231

end
