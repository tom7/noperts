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
    0x1e5dd2dc8e676052ce2b77e2ced4aa04b9502f3081bb64068ad272cad323b9daef771551a700eaed582fa8527e23369cc5b6232e708b13ade6d8072849f6f949e52c5a77bdd4e1aafb8c7139555c278642d57236272bb10098bc3caa2d7726a071d6c19b0799df79acf5bcd2cb4eb434e0e79958c5dd420cb06578c756b8c575eb851d0b55d18c1741235cb398b6c3d77b85bf55b38c559b4f8c686f9379980dcf36995fa13a194c68a99d4f3d7e1e9d6c96cce677f32cd1eb83d1013ea869bdaeb46c23ea869b552fe8837e0469caaba36e3436998da72ba639a5b8d553bdb8449ccf38403b5c628e52f4f17806d39555934757a2684b5555d14c09a72bb3b415343945b12b4e62bb9cdf134e5557ed4c81b4e5544e36e0cad3aae07587934f22b4e5571200e7134b424239e5da7289d073a6769a9470b131c5999cd557a07a751b6a662e5815768c9dcd39492c2385177a2ec7d7305e96769554e277e6889487a94c0b768774da67de16b014761e7b7ab7b9b16a6de17e7734c575cd57ed5369ccabc3a84d28d574736e32b9aaba25ba53bcd244ca1eb16327cbb9bfbb5c729076c7b4ee934a3554444)
    (by decide +kernel)

theorem part_2_2_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98bc3d6b0fa982454755bc1dc5dd0fa9561b1e2d4bbc02744bd6db236a8245a93bb092cb6c743c52ab4131787893e32e6bade876a46ef3df01a94ef2c19a2d3bbc2462214496b4b821a2d3ba9a8131b87ba7fc289cab7b1f3bc46ab9b6275dc4f82dc95a29e9f70dc6e9d31399d098ec3cd0aebcfce8cefaa6516baaded23572628b52e9625db136c8cac4d0aeaefc8f2702a6511bac0ad786993552ed11a4d68d68bdaad7b90d44c9a71ca5c4c33711a4d55a469378c2dc85934eeb9763bfb8bd76489ca374aab55ccad3ab194826370f3d71c325cd2d1b2399d5004c5e1edba1d5f46c19a61abde5592c5d9ac5987d91c064b4a377dbeb2ec62e50acedb6a26946ef5d1a1bdbe298da55780f9c03299c3506d2adecc6098dc3c131b879ccd6dab241b44bb931922ee31de3f62b46bb871a6a0672ab5588d9144e86301764ea0dd0578e1e17f7e5e854596b8a314ef0fe688a47b192dc28a36955704)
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
