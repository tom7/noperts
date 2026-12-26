module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 47 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 20480, 24576, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c6620782d8cc10f1ae4ea1839c90f1548d7b002527ea45d21598023ea74d96342e9a2ccc45cc2d8cc10f7171465b834fa5c36f1ddb21b0e888295774b0c3a91552159c88b883db4927a880fd1b58425433dfe2362e2305a2b4b158aab6108704f3d03c9858cd64e2a65649610870c0a574b728cc3d0c05a17c2b604870c0a5902d8dc10f3e6b0d251b64a530674ccc817bc846ce5b439ea3a666558f93610d3fcfb4067455589cba72cccbce5849d912a4a63dd3956af6b47376a4801d391ee92d664d4299173d01346225dcc92c1c1f48a0268cc8ba6eb95ccc7c075223311b0cc13b99378c93d8aa276be858f7cfd31c34b240144c91b1059aa436b3da29f60e688796d60b1c4b0c4caa9c79526f422e552ee21676a759311c8f0cab2a2cd37cce63352d862443bbd9a2d7cd61b5d70d83d87245d31c0a3)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
