module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 10 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_22 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 12288⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb633023cf271d4614b1774ad1a753b82b2c70a98a4441659e27a34a32276da1df50cdd8a40f37684d9295fa3f7a27e35ae903057590b633023d238ea25c9de0e3b11edc257a019d9c1c709084567d66d7a341d72b281839a9da9442d44135aaad2eccc65dd7983ca891486cee1b0d66a0341a58ad8612d4e84be1aa034ab3669b4944ee198ec583516a79d4cb631ec848708b301266c8961edc50a1c32ad13e906e2a73847129012dda429c90873e62520254b4a69b61c860e904add009f617f6064c60f58c440fec32d5e9038295c055df9a9c8aa2f3c243babb6e58a85d412f0cb7509707c882127708703c9af54950b2093c1c13d4e064c1e21208d0830c8307378c26cbfce3a9472f50ad79a1c33df005182d8dc08f05b1b811e6fa72cd11acd40acfb15ca08d501e5bb09348c6bbb7eacebb5a2697e2028c0a6c3f07c249a4cad53200cf79827c9b31c8530e47d1ee19a875b9082ac8c616c6010b2)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
