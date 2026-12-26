module

public import CompactDeltoidalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 25 of 25

Written by `search/compact/write-lean.cc`.
-/

namespace CompactDeltoidalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7a165700070f387a1d32400c4f387a2300010f3b87a2700800f07a2700040f07a2700800f7349768dbff5320d1891a519902008d014bd86adaba9dc02007c5c7008e1e894c00033ce0a09c02003c2c275433bc4002783d13800027b379c551d35c41f1d926b94cc275415cea01003ee53308533f00801b4a492ed1b48c1bbe55834aaf5c574c2b3a72c2c69254b8aeb7365cde6d8cc275415db84d7cc874ba4793213b003d24b4d6e7e83adcfe303a6bb542c4cca8ac2e312eb056b5afb4a1b6b102a9d15dcba3a6ad02685572ace69133dd4b3b24f32628d735e6bff305c462abd6c0d08a72284a9736585961cdcdf6bb6929af366d8ea0f40bb155e6ed488efa55319ea35940c0d47109022ca)
    (by decide +kernel)

theorem part_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactDeltoidalHexecontahedron

end
