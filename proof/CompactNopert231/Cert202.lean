module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 202 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_194 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5ea2179557c5bf442b57a4e250baf6a85ecd49942aa4e3d4eaa986712baf49ab1cb1346738a4a19631e4cb051250ccaac51096209348950887bace634ce4275a6575ea9090d133905d673d03b240a59c953e4c705e0c1779653495d0f745c08205aa54c5ec7f528a285564af85330ab0b9b9da01d5532aa6a91e75f4e57cc1dbb4070d299b059bd4194b473a6599a54bbb523b9aaf2967233a15ee13e4c1cd00aeb3a0156a43b2272498b2a7a4bdac7348557a7e58b7139c52575c49fbdc28c334aaad09a56def044c94179fdb10ec5482f4aa752192d038e37d03c668ec4ce19a923953a347966819a956a6229dd75b94c87a9f7769ff7dce8c02f580255390c20b5e95ea5b81feea55492177aaaa9c69eba9348c2eb45a5bf6a3fe6354e40779ae6a7478317a2779672481deed39abb1cda73ba2d6a092d4f3f9f313a8525a56616ccbad1b00f420e0090688ee056878e42fcd489a923082d17bc493392a3dd03f22c1bbaecf3a81201a2eb8cb43501004a67250c16c29c)
    (by decide +kernel)

theorem part_2_0_195 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_196 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_197 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xecf73c4cf9435ac66b4ba96d8f26b8a52fcba0fa9e31a0e2b499d2d4ab324ce2ab4e621e2a514caa99c4aeb6af8ca76972559531181d8912c2ac8ab60859c52ec077daa0915995687a02172caf806017700bd5d1ff138a4c495549bed0937daa205bb501a337a4b2a748b69f4738bd6976915732a98dda766df9e2b495d133f4f1e90715a4ceaf367863343dd932c0555542bc66931650d09de4117142b11690f96d7248cd2a7e3608e6c57a534ce2175ca7324ce2ab5035113d1a62755d4ee24c46ab7e179832ad5a9d4315a5d62935b062d13754315a5d69d2af24c46a7a99acfd20cf14ab1d4267a126230baf61b9431f01c5ad54fb64c989c6195e91a523b4a7675b54d53138c328884)
    (by decide +kernel)

end CompactNopert231

end
