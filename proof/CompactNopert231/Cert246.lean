module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 246 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x22170f5eabb85f03d136b15a48d74d19e7368515a55f48ff8a95392d25758172cb658c41111599d8816270f1c5fac9922b55fa476a9c56955cfb7530ce1f9c412335a4b2ac2dfbcb922732b100585c3c3ab036ee4af21aae2d2bae291caba4db5b1c031a712bb0a9d4e9ef72ef10d1ee6e668e69c5a59507738458ad56b27dd8d416454295cb3bacfdd64009f4aa99858daf9001a9d123754e69cc59531d02befd3b90b16add9d45eeba05eb255cb311d2e20989c3d0b4f51d1b19bb236377875ab5e3f13f402d96078c167183966d5eddf24e3955516e7556052b56ab600730be06aa4d62e315cf663190b929d2e4ef0a2cc3af827157065d2773459c5a695c8f88b646d6518d31a6d2bb0eb61166656aa1f94e662aa8c78aa0368528d3ba57d7c062ce2d5caf0ec73edef042ce2674b7ace026698e5ba81758c062b9ab3cad66aee9215c75499b2ebac8569d546af8dec41232c295ab3ba2dde90656ad5666ce115a7551a5f7c6f0295c655b35839da14ce6aa0b884)
    (by decide +kernel)

theorem part_2_2_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x985c3c2b6bc4678a550985c3c7f23c6c6f714c744714d4b00e38b5269541d74a871c95891778075c52775e5b1a2aa0e28399af9be1ec2e3c8ada8aa66c68a4eea8d04c4e1e2f3e88f14aa71736c678a55698ab0c27159abf4e5b857f00e78b52693ea179a570574434e2a706d61519da8239965d4d169dd126487caeb721a2d3ba138804c2e1e5d189382967531471695d69abd369f7a47d7c8c51c5a92ca60b88ec5e79d0b20b16713baad88f3c8e658b4ee9eb76bb903a90aa68b4ae95145dd4de19042ce2375aeba5f3664a878b4aea925e18dde57042cdc376341313878f2cb2a741b52a7751a312ccc696c734d11bc5264345a773bd8c52898219a1cc868b4eea887edb57ba083eb576e40fa7e03167169876c691ad66636955884)
    (by decide +kernel)

theorem part_2_2_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_2_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x984c3ceaf9991e2949e9b04c261e42af5bb8f55c52aa61309878cfb221c4c93c5caafbdc63c0346c4c369d18d1ce0e34cd38a4e0d9a85ddeea23c529b2b60986c3c1db66708d149dd4c261b0f11b25c6bacb1071699b79be73859c334e29b95cd42e004c1e1e2eba486d2a3ed738b07c66859b51f96cd771f8421da55634130b879ce3310db32a5f17d0d9aa75234a356210220f0f344e231862b47e2e7e12b1aab6a948aca477fac8fb3315692caab5b7a315952e56ceaf8d1baa719acaea05da2b8951ec3eda9edd8d1ab2a3f37d1f2a6d2f6d908d8acaea95df9322c5a77545e0c5e5559f75eeba769399ba62b567774da754dab2aae25716b1e49474aa80c58b56d79baf6d2f6e86f8b91ab285a6f23388f54193cdd9042cdab75b6ec15c5a575c4f38caa857b55c687a436acaab8e708f34f0657b4eee72d44d595569c211a)
    (by decide +kernel)

end CompactNopert231

end
