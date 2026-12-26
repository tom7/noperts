module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 21 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 12288, 16384, 16384, 24576, 18432, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xe3061029c1f84f3e6caa1029a4019fec2809c0b81f21599ca1ca02adc50bd1bb98ab6640ba98924020ee989d58728c8a7707a47217c76dd5156e51976899d29fb8899a5b6e8c8f775e0e5cc0db94a86a2e75fba358b900ca8629dcb9b48bdd39201862803a356d9ea8d9a9a05036c500750ba7fc6302e852bc2b428e1af38e06d9754c16822fd5ba1199cc29aab46f8e6e71e2d0a74ac78b972daa4d3b0d5ba1401d6e8f92b673033618b7517db4b777129df3a81b62803a13)
    (by decide +kernel)

theorem part_0_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 12288, 16384, 16384, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b19809e602809c5c32db2e60451b0ba42809c9bb65a6adfacba40058a02f3013d13)
    (by decide +kernel)

theorem part_0_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 8192, 12288, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b18202c16c661079dcf8e5876624edc8032a1add8911b715da513c9a806dc300e82a3b0ad992eae05ee5dc4bf2c9125342da3835dab27ed2833160b1605ed9be52f66f0f4196e58cdb2e19dd83e8d8f03336e08674b78ef0e277afe4576b65ca8075380692b731391d6aca021b126f3c2176ca50599386c55ea71f93570c9ab698df803923482c195395601d6e728f3dd8a9c918c32601d840666702bf9eed81fa3c981885e59c07a86ac987012b016c6e10793e6d96a9b1b05d59086d9abab5e2d88cfd5930eebdc61d7356fc9aa8e4b49e19386ad5960924ca48c57949c168add83f372ed434968c26a0a688264986768bcd52b358b502878c265e0aa32a95d77d6720695608c3409880f05593767094c347a0a8aa0ab0eea8e7f8a68a456d09ab12f2506a9a2b5660efe645325183a00b94d86ae2081655b4261804a5a11e0317bd56dc364554ac58774fe8c90648021ab5405b1b841e5856e7822d23baf14facaec19cab5466596369327141832b32ac9867133616622a561c33b29743f9aea0158654a9097cbf601cc0cb9a230c80e2c3007bb99139b216c661079f315271344314bac1b5a17071f9a1d3125c3acc84362e042ccd4d7ced14a935af4fb344e532279c22ea2452a4c3bdde21f30a3)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
