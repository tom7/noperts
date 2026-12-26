module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 245 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1e5dd2dc8e676052ce2b77e2ced4aa04b9502f3081bb64068ad272cad323b9daef771551a700eaed582fa8527e23369cc5b6232e708b13ade6d8072849f6f949e52c5a77bdd4e1aafb8c7139555c278642d57236272bb10098bc3caa2d7726a071d6c19b0799df79acf5bcd2cb4eb434e0e79958c5dd420cb06578c756b8c575eb851d0b55d18c1741235cb398b6c3d77b85bf55b38c559b4f8c686f9379980dcf36995fa13a194c68a99d4f3d7e1e9d6c96cce677f32cd1eb83d1013ea869bdaeb46c23ea869b552ddeb1809d84dc4ba0315cd3ba738f1ce134e51ba9cd2dc6aa9dedc224e679c201dae3147297a78bc0369caaac9a3abd13425aaaae8a604d395db0fe89a72aa656a4d0215a7547654c89b4e5544e36e0cad3aae000481d61e295a7571200e7134b424239e5da7289d073a6769a9470b131c5999cd557a07a751b6a662e5815768c9dcd39492c2385177a2ec7d7305e96769554e277e6889487a94c0b768774da67de16b379e44369557b7ab7b9b16a6de17e7734c575cd57ed5369ccabc3a84d28d574736e32b9aaba25ba53bcd244ca1eb16327cbb9bfbb5c729076c7b4ee934a3554444)
    (by decide +kernel)

theorem part_2_2_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f5ac3ea609151d56f07717743ea5586c78b52ef009d12f5b6c8daa0916a4eec24b2db1d0f14aad04c5e1e24f8cb9aeb7a1da91bbcf7c06a53bcb0668b4eef0918885125ad2e0868b4eea6a04c6e1ee9ff0a272adec7cef11aae6d89d7713e0b72568a7a7dc371ba74c4e674263b0f342baf3f3a33bea9945aeab7b48d5c98a2d4ba58976c4db232b1342babbf23c9c0a99446eb02b5e1a64d54bb446935a35a2f6ab5ee43513269c7297130cdc469355691a4de30b72164d3bae5d8efee2f5d922728dd2aad5732b4eac652098dc3cf5c70c9734b46c8e67540131787b6e8757d1b066986af79564b1766b1661f6470192d28ddf6facbb18b942b3b6da89a51bbd74686f6f8a636955e03e700ca670d41b4ab7b31826370f04c6e1e76196f38457346fb011922ee31de3f62b46bb871a6a0672ab5588d9144e86301764ea0dd0578e1e17f7e5e854596b8a314ef0fe688a47b192dc28a36955704)
    (by decide +kernel)

theorem part_2_2_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_2_103 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
