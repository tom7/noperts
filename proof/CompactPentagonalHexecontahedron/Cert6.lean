module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 6 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_13 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 12288, 12288, 16384, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b19841e71f10b0073a426a0f6d682b5679d61d79401d901cb6e8e3015df8b74f40800b344a35d0446187200161c33ccc85cc5430b6c60de0abccc7386161c03b403073b882ca87a388c0070cacc5383630fad003c0e19d95d820d656e389438b0c01e8941b291a717be1b9200782c33d3505cba3a3f723c181978e82e8ef16de2c00b80b89864bc70d00340bc967f1d65ed3c7e8c606017cad10bd038d293e306350322161de9541b26597ab1060e73083d4620c1ce8630789cb6f7b31f0c5adc621f76c800b3af6ec2e014)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
