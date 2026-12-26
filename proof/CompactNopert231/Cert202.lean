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

theorem part_2_0_193 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5ea2179557c5bf442b57a4e250baf6a85ecd49942aa4e3d4eaa986712baf49ab1cb1346738a4a19631e4cb051250ccaac51096209348950887bace634ce4275b58640549fefb8949559cf40ec902967254f931c178305de594d25743dd17020816a95317b1fd4a28a15592be14cc2ac2e6e76807554caa9aa479d7d395f3076ed01c34a66c166f50652d1ce99666952eed48ee6abca59c8ce857b84f93073402bace8055a90ec89c9262ca9e92f6b1cd2155e9f962dc4e71495d7127ef70a30cd2aab42695b7bc1132505e7f6c469842f4aa752192d038e37d03c668ec4ce19a923953a347966819a956a6229dd75b94c87a9f7769ff7dce8c02f580255390c20b5e95ea5b81feea55492177aaaa9c69eba9348c2eb45a5bf6a3fe6354e40779ae6a7478317a2779672481deed39abb1cda73ba2d6a092d4f3f9f313a8525a56616ccbad1b00f420e0090688ee056878e42fcd489a923082d17bc493392a3dd03f22c1bbaecf3a81201a2eb8cb43501004a67250c16c29c)
    (by decide +kernel)

theorem part_2_0_194 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_195 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_196 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x767b9e267ca1ad6335a5d4b6c7935c5297e5d07d4f18d0715a4ce96a5599267155a7310f1528a6554ce2575b57c653b4b92aca988c0ec4896156455b042ce2974234bcf1a0cd38a5d687a02172caf806017700bd5d1ff138a4c495723ec9b4d1c7296202b2aa01e337a4b2a8a21b54122b52a2b0a98456cda65018b15a9d133f4f1e90715a4ceba93a50c546dcd349ae603227179a50d09de4117142b11690f96d7248cd2a7e3608e6c57a534ce2175ca7324ce2ab5035113d1a62755e59c23c52ab7e179832ad5a9d4315a5d62935b062d13754315a5d69d2af24c46a7a99acfd20cf14ab1d4267a126230baf61b9431f01c5ad54fb64c989c6195e91a523b4a7675b54d53138c328884)
    (by decide +kernel)

end CompactNopert231

end
