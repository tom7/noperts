module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 34 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 20480, 12288, 16384, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7d631600e41263367f4d69939be9a35743803c1309f1602809d3832c13ca4e5b3e3987161803b28f21f62cab5728684383badab987132b5924df30042805bbbccd0da2779b1db424a1dd0d161a50d59fc647017b6a8ce870b0ef8e427d170943a72cdc98fe7ee1e3ba1cec042d8c0116b8adb637f6693e3037221bd5d8b078f0de8d0d700027c76bf16454ac1b8a8bc6eddc16fd41b3627c71c2e60c84fb736dd6e63b083ac470ef40126ecd81ac16db24674383ba028d171e7393e62920072a85bb0718f196e60458a0ce990e8ea7206dd8b3b995022c5070d36a0065ce9840059b860549da00141d60c24cf395d895605921514e858174057774a14e682908602eb22d21404d084)
    (by decide +kernel)

theorem part_0_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 20480, 24576, 12288, 16384, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb633043d06f490216195fc22e9c400b3af9858d0002cdf10b49cb9c9808e2d6e4b92362dc2d8cc10f1ae9ee973fc91cca5401e710b261900166b8b2af3c1003916a9ad959b4dce2d00e8abc54068a3c3bafb4e4ccf461878b0ee9828001677085a12f965c820d4950c2c380751a00059bc41d33edcf8200161d6f844d21498e8a0c161d6fd4c8ba38839f07cd682c60700f7040da30b637043ce70c783951b0b1a016c3e9c8fa47a58355d614300b7011749538fbcab80baa45c485e6ec8bc0052caabdc27ef06009b56719c959e14ed1ce18f424cf812ceb3c7e3430094538dd8c33c0ea806482c53208305875ba1133d2d98a685350642161def10b3c2c645f15c50642322dee444cd044d8aa22b46ce5863e161def222e4c710c1cd05c76384c61e7e0518f058776009c6d0d73223c95b9c642782dd6dd86485e8292145870c01dcd15873f05190de2bd50910c861d50c1882d8dc10f3424cfa08baf3ea3210b0ef76e07d218f9d9a5fe423b31c1c5c24431ed0f1236848e362dc439e3f741ff88de4821fb91909f22333709a7923180dd3fc903c218a87897879d731688c8c7bb813482ab498c161d7e502e0e9b0499bea8a10c5601b561f4616e151908a8b7539c98c7c7710266d8376884b524453e18c76da2764c3c318bfe03c018992d4)
    (by decide +kernel)

theorem part_0_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b192b961e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
