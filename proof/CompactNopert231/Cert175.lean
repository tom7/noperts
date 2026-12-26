module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 175 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x21479d8515a46e8442e1e7a6dd835ca2ab57372b8bc2d62ab9452d73318fd388e295626fb0efb5f5b01209b98e39452ec7a34fc65a0ed104774d30b808040e2a48254e4a139f1584803b5c326a21b7950394169974668130cb907303e9d10197048c12db1304980d529aa63269c99c56a1bb104c2e1e59f5f04924b4a5cc672fe21e9c5282d2db19f3a9ceee56779564063ca0874c749d72bcc68a5940ccc3699a71ca0b4cab75b1e8cf14a5c8db25f7929c3b91024b1e0d4baa3)
    (by decide +kernel)

theorem part_2_0_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x18f058579c601cdde7dcb27add3ce8931c6d15bfd4c59c56e3e5f10989c3caf2eb585ed0454a20754fbcd8e4a2a8c57ca7de6c7251555971c05a58ea425df52980d28ad44962c07318f9b8aafd497701a515a4b2358d6835d166d24b4aa9c2a9de4a725955669ab5cd1125a9d97d164af530492d0aa69e24ded974d3990f2ddd128adce5ede713d228bc80608192d4eae929f6341864b2bad3c81f8cb27aa75ece86fa05294bd8b3485d63134f733c96814b27a5d29a8dd940a5b814b3925d056acd5b0b46a927a4aeb64c16843a3e0f541809d7080afad8079c9e9286d89ada6c3d8479f2ddb264f0bb182a7530493d2aae237cad7ac5e954b4f3da12a40553fb6905dceaf5a032a4903a56b092b0a7ab1f89ab562e1ae3e0008560aa7c739a8d29db42fb5c968d8c04e4f5247a92bc3533632ea6a07a46e9d90c3eeb7a500f48dd5f546034c86a96967d6c5896fbe057cd20742fb32db6873c40aa90c0e9e876f417be45f05603d23758e499e4ce608998c0e95127f6a908bc95ce35604969756ef64764e276e252f72899327ac72b6ab8e771b6e729a749d2592a804264b18257a728134c86aa89c53db78c5638bd267585f14f8076e1ba034e2b23a59dd328ad2ac51fdf22d22b4ab1a)
    (by decide +kernel)

theorem part_2_0_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 16384, 24576, 8192, 12288, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x24deea60915a12fe6336a32e53c1962b4b5cc7cd437ef908162b4aabe2b29722e49562)
    (by decide +kernel)

end CompactNopert231

end
