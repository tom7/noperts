module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 41 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb6328ee16)
    (by decide +kernel)

theorem part_0_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b0f4770b05b0e99391e770b627103db082126613585d854392ad9a55944a82dc6c084870c1659db7986738a34942090e19c8042e8a5041c3192485d1bbd00814de207bc89f94aecd5890809da63ba854d504a84ab154c38ec4ebf678514e90ca99890e0a56d80417811ea701607e050e182abea136b396c3edf33a04121c33bd025c9c915fd3d1373d5f68aa27408cae6804e0d890b2f9342700417811e85635d392a7347e8488276ac41029a575f13f42455fcefb0c56daa4bb1550bb88cbaa6c21be71bfaa4559c5fb04125d8aaabc30659b2091826a7e9c1966f14f84c2acb56a4e170c8d856ac824609a98b68e899d696ac824609adc5a1459d2d56c11182693294832cd9048c136412304d45a6db120ecaa943a9ead52d30c16dd84fe7cb562048ef0bf9f2d58d2740205348c87e159bda92e7bf12eb896e6dab12025b71c23d8a3219e7cb7e2414b3b640849b2ee538fc7c948104870cef50975792eb8c79850c1013bd08f28d10880b61f1033d1a)
    (by decide +kernel)

theorem part_0_99 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
