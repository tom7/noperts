module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 25 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 16384, 20480, 8192, 12288, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xd14e29720cb22d77204ce16f28c7c7f681745294869c9b218ce4438284dcabb9734eb9a0c7e895fa8e8a15194ac089e9bd8dacf6d3ea09b2312fb0817256164ae1546a15f613425027540b63b203cea60e30dfb704aab4cc4fe502541de926189948951fb5cbe079b344526d7132a1a2742cbc080849b2eaaaac9d440193468592e426a2dab0007813b2f244784885cb46bb10991144191dfa2775c16bd5713a9f5454638e75990f5710f276073be8e6f80ac78f2110c052e5243b1f26b632c8c539d8e8873a5499c67c8d1ef52b6e41504edfaa3d242ab21a574b3b7b74253a716115823cdbc74409d91a62dd54d54ae68c0a44744ed58d21d427751bc74409d2141bc26a82126c52713ce671f1d5dfc0b9b3a7ad79cb81d90b3e38581bff4209c658624bbb51580189c9cb3e6e09f78182b40f109047b78174616c7004b4)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
