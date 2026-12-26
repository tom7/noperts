module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 18 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 12288, 14336, 16384, 18432, 16384, 18432⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xe72060d37d897794084c67a6fb167329d151e2ad6265509ab21a1ab1ea861c8b5290e50b55184787e34789b786e4aab20b846e3fb25b32b23434ca8aeab5ac0d311ec18fbbf93062b4325498bd731ec295161aa14bcedc6a4b169cf62c5bce61f6c58a0328f1de9995a8d008f1629d0e7c8f26a5b323d54e0afb9967978947ca86add16dcacd53a14d6cee54878d2a2c3162a5b724eca682322f9b6aa376950e08b15285008c8e1b16f459f8950380c89461b31af3e6aa0d6bd1c43a17e843c6e7b8bb1864c33a1461e9dbea94caabcd564e3c8c369d32498b6ddd0a989916ebd9d0e60591132306013588674a0deb1d0abee1b22869ae43bb62ee38454f489acd161c33a1ba4f6c5f2dbd2b931e19d90d9186e397d5d43b13219d4f4e9030735c98a3d1fad5659acb6abc9a4386ae64580963ce638e54a0a7da5e5c357322dd809)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
