module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 20 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 14336, 16384, 16384, 18432, 17408, 18432⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1ddde47097bb41de85773d34d01ac0f0ee9af74b63ae1802a89767278e3b03c3ab43c7d14b3cdb3bb2bc2cf53e107e0123ec4f7e1e5458db1ec965da53d8ee245da55ec4f94845ca17e695e4c31e8a59947027e25a937965fcf8a847ca8190dfe8c66767836fd280b01637a9459336e1bf2b2e9c9a4e08661ba5462fd762ee5b53274ada99b705d0f972de25eca2dba0239d5e219f1ccdb7ea804a524b93a1c39465502a8397a1a627558ca8629d117316653a9a1ca16ab6989d93732952b0162981514d362b8d29c8b67b66755e6c74202d3e5a31fdc1262344017a9ec861b416025640b32d44b1a6e62b6e53a02ee2ccda76ba390cba1601d280)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
