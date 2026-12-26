module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 37 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 16384, 20480, 20480, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5c21421ec40f49b1840a7b741741890904694dc33491af3b8afd08604ff84177cc784cda0254165c82a5d896757e84b8274aeb102126c02921208decd95347331813f42a8da79769beb0e256cc0a2b436ff4a0d86758f894cf5b036cd15a4f8a8414af3758d151e92825a2122ecd705a155a0784542b46645db6b5edc8163560564722880b553218afda110b6964de8aaa2d76b692c0909112ec411adbf2a5c1890e1013a2b21208f708b28c2d8ec08f4)
    (by decide +kernel)

theorem part_0_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 20480, 24576, 16384, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8ec40f07483073d19ac2e16d30c1cf7d04d1c392c9b26e4124c382761c1e52ccd7e81c9890cff68262b7398eedb179dc8315943890c0804ad711153237a4501090e19f1221b4616c7020b4)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
