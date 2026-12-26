module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 24 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 12288, 16384, 16384, 20480, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2cecec1d42bb6ab41c2c0bbff03183a42809be09640abb1ee11cf8e280805abe7b01ce0e16c660279dcf276f4f555a8e653400e93c2beb8d6c9363ad093550713278aff77ae98d7b33bb0f32adba726c58ad4480ecc811dc5c6d4ac48d295976c74cd23d02e6aa426c05b7d6c972b57213a8168385ba22af69e8fd0474845807616eec9c50272da6b96d5859b1e29d3b6ce8b9218100aad8400b3581374b73732d44022c50076cb96ad53a9a80058a02e908bc3f4c9811c295a35fba41b39201162803da6494c84)
    (by decide +kernel)

theorem part_0_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 12288, 20480, 24576, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8c1016)
    (by decide +kernel)

theorem part_0_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 20480, 12288, 14336, 20480, 22528, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1a202d392f9261581755f018a5af8e5a5436b199ca11d8312e140ca61318b21297b9d9e61dfa61ae0623ec809faad831325c2cb352370a138c6d82e83feb532f50f8ae8dbcd740d69fa69660735a41606c7bee02983ca16f887121b329e2bfe0dcb62c1dae51da521decd0e6fcb343174c0cba658e00362150d88f775440451a02753328741cfd8aea5b132ec4b1969e83d8b0562417f1b8346570d82ac45938f568ad8b0552d9d30dfcb56a9646c514a9156a34959ef2d8a72330f82e98ba0190c8e67188baedceac188502ecc0470dec39a48a058b008f48c0da4b42b678976d5303d8b05a5703e8e7e4b87709983102a898690f3108b160b4b026801accd0c009ed535b5c21796eea1b46ba62c150f013c188270853)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
