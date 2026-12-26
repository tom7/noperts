module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 4 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x777790689b7655555e7aa44ed73a572e48b3c78675fad2d1df11a7b6a3e2aa42ea94d30c1cd7ec3266c9664e2b942edcd072352c4515394219d71ae2845493f91942c3d595099b4297ae6b51deb942cd586c9d4174d18a12a035412fa47eb03e79b9eb61939e7833dd13012c4a998ae61a78b55a077c68bd196c5ca819c098cc49890c0a5871060e6b7b7320baa2b7c19c757b763e40cd814220313e097262435a82dbec21fd94133e0977504d2c1030735c7c81a656973aa3aae5403a876d7fac26e8c9316eac2438b060e6bb7a5f31591d0228056d6a68362799272c7c47d98860e6b9a080166cd1172088792ecc91c0fca090e1813baa20424d4a0e5d462438452d858ada00b6240859477854d9670b9b73002c4870d28c4400b324a89e72a9034d7461858700e4c6115c805b12102c82d8900968c2d89c40cf40b62711f13cc85b0ef870b2)
    (by decide +kernel)

theorem part_0_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b18f8ae1e)
    (by decide +kernel)

theorem part_0_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f91e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
