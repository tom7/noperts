module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 276 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4036b6ea409d4d4cc02cd68fbb5e7106507daa87d535b4e575b7b9b967548e5aa600c76466224a079c41bf0d99caefda3ca9b4e55547b02870067b97c00a5da41faef4f9592d59ca18a0a7ee4d94319a230f7f60ee8eb70495630d79c4195b87601ee0f767a6df2726e01c2e69c52a6e3365b6b380c1be8069933076b8e20cb96cf2c6d385544b42a376ba0280cb38770d1f7d05a713a7b58eb0b2a469d5385b95753ead3895ff857be1c569c4afb4e8d4e8d343cad3944eb5e95a3597c8d4a7019a7289d308b8d1d043b56ae54e9a44c43ebb4e2566de1b5a0da211a7311d2319d77b36a269d5de525b9d2a277d5a7289d7137cddfa6455f1df76c1734ee0931bfe83646469caa9434b83e2e5d868d9942ed8d7c03a47314cbd033b4e513af2a7b2ac74d68d9942ecad56034ae8628918cd3946eb098505969d4d006b3e162d3ce1e21b3285dea60c91ed672ec246cca20cad5ea929a4aac6222abaa0ba9415a5189d395c0a8eaee4414da57584c482c84)
    (by decide +kernel)

theorem part_2_3_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x79d6af87dfb552e89a30a375110e2040084711217d058b49c76b3762b985ab55b9795e7b67bbb640338db325ab386299ead1fc2169d56a8e83cd540ad2ab9bf353be185ab4ba6dd9209b9ebcde8fe36564df5c2f6a872dd9173f6f6bd02f6a9db320d76902f6aadb7089d3200e92f09ac76a42e4b2d66667082d5a916d9a1d5c948f205e94a40fa6173200b0d978018056f4a7bdfb9063b9627590cded48edd2e0e7556e82066d4b5297d184c282cb561970c2f4a91a6d4aeb3d90334a910da73543dabd185ed4bbdd679066d54f5306b6cb95d0336b1dd7a63c30cdaaa61d7eba8a69285c8f6d184c482c84)
    (by decide +kernel)

end CompactNopert231

end
