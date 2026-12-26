module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 221 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_15 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x158c9b5df9081b76a55c5a70c413358d3489525b97f1dd31e2a4b40446098405935ee50d8bf0d8618159ac268b5693c427f598e8334ecae0928a4ed071f38e7ba7598e48ace982b18261816469b47b4ce1b26274c2a8c130c0b2730289b2d2b009dd2fce18ad2d8929ce6d16e86d5044ca276c00f9c72e5c03dff0a293a30ad950e3d1257c4839452cccb6098305932f3779cdb58a4e943a9cc55d9a420e294c5af9cb139243d7248a46aacb6db18da94634caf662cf79162732b571d6ccfa714946eb472fc831b4aaa88d0ce8c9a698b46e80c282c95911577839cdb9a88d46d624b2b9666ae72eff159629395d65d4f362bebf95d82658b4e51ca95cf6dcc6d2aaa05278f54b9042267233ae5e69b85322e0db417b921a516a4b6bb3925d3d809ddc46f521b1a516965605060b28e6d0ab821671554de2d0c0364869c5aec6f1d228d96c64ff97ad52cdace4d49876b952bc0ca43619a7168e570ab4ea28f139a372d6e38b4ceae1a931856bd0d38b5d704613080b2)
    (by decide +kernel)

theorem part_2_2_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x16cfc278b56d495c130a0b2d9774a293a531704c282c9b2e45119e294a41b1c5f2c1a6274a02e098505938518f2b550678b56e4d9f14ba569abc9ed04fc04fcf4039e2d59a4958de813120b20b6b5c290f14aa5b3f09e2d4b9117209890593609efb778c15765cc29352eb05d7f3ab816acc066c8e6742624164e076a3d631c5294e9f2a9c6a9d1b2738d236b9a4d4ba130a0b20c79ab5bce4871b50abb6f280b6a0d6d365bb5830e2d4a2531ba30cb96b446ac58ab59584038e2d49e48005e75aed736c8ca84c482c91e5b1cc6d4ab1885a2c318ad960f56d415d2f28e2c49cb680c282c85cb2dff9cc71495d513788b11a50a64e64d83916c0e7a1bb45272ba2b0ed46588d548f303588b368dd517dbec0c6c4aa00b2fac392cb5d32b77cb0e5b9b100e38b1272db0fe255a322e0188caedcb148dd64c4be6b40a5899495738924a83b42c46a4071a276e253e72c6f3081dba4068cda72cacf8d0c659b55503acdb4a6f03991f9bc8b34ecbba50049a728b6565c674334d8aa7159e9d1fa741db3517e802047e9f1934a2d2cae653d46ef4f46c8e67495a0e2f65cb4759b4c575c61c1587a6334da575c6b04c8b36aa9c2ba0b57b72ce2531a716bad64d11a6d55474b8459b955f3bbdce5d2b34c35218f9cb3763ac8db3315d7046130e0b2)
    (by decide +kernel)

theorem part_2_2_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
