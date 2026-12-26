module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 39 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_93 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 18432, 20480, 16384, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x315dce92a0c2090a09e6904d4f196c37261448604f384174a23bb83de504d04ab1cf68b5b6a2498255867110e5b112ab4540def33d4c4a26bcb26e92e50d5c7a6962cd66699c3298fbc5831f89c0962ac986056b86caae35d0d3aa1ab9112eb7665fd2d166257961813ad0d19e7cdcf40d5c9897516a317616324d522890e1813b180519811e29ddabb902070cb3284db8bdbf5679e6a02432c3085decd96c69968658710ba44f4372e7dd5aea997890cee570ecd3e9d1623e62eb53067626787bd72450e5c4ad2508a6c1ce5322f1cc2b53c19e1f2526ba77d936a8cbad6b929718dc)
    (by decide +kernel)

theorem part_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 20480, 24576, 16384, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8cc40f07883073970309b2992021273a05ab69ef6102121c33ad652d5b77499d01090e19e0721b4616c6020b4)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
