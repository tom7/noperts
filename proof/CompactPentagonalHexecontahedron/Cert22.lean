module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 22 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 20480, 24576, 12288, 16384, 18432, 20480, 16384, 18432⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf1f073934ce17532d26e662c374ecf2b21b71f0ed0a5dd1912ef4fd64ddfd150cd596e9d11d8e00dcb961cb32af0fd3246f57344a66dba14e8ea2e2ae9eebc6b52c56acb74ec45508ee70e501540939552c9f504703b63f10e51902ec355f2b67345ad8f02aa9c2310517508ccdab1a2d78a35ce4675a59b765b73992ac1ddd99722ae0db845d99b55172c8ec11a1ba88405745d5aaa9659a8a879a514917362f05d1b0b29b899563b89a51fe8149a362f05d31372b303c0540814d7ac817c797a4e9b93b9553e7adf86758a93152b7aa526c0f38a0a9ccc7ba2b0a994c21ad058dc55e91c38c445e718043066c450503681b17da4914a8455a16596479d95a56138504744acb98c3fa69bf09ed3a0b02eed0cad37d23994aaae0b02eeb7f121d1ee5615a72b3efc4d39c77937f2c6b1354a650)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
