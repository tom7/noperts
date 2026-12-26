module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 24 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 12288, 16384, 16384, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8cc04f52d9d0daababea5703a9d1d243ed6296dd0b68280809997b0733bce04ed48ea15aaad1c8f00f3e0a624936f28f5b1c82e53a36f710577a680c3682dd015dc12c0579f4d90a942c0ba84072e5e8cdd62eb466c5966d3adbb65719817355213602dd2d1d33742c02b731894d50639d0b00e86d3b2f482870b5402f456fc667d055c5002c50179c00be77d6189b3915ba00b23ec95c4db58131ec98a160403a1c364832337431500ad50b773a87746e6b5db500e958b7538a3)
    (by decide +kernel)

theorem part_0_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 20480, 24576, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1899389e)
    (by decide +kernel)

theorem part_0_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d874c9c4f05b0e9819e77776c450137c09ee9930228df827a00417809ed4ca9de1028a00afa0a6b2729d1e5500282abcd1496c9af67a192d415685420a0a05d9b41c2fa4e56f91acc5050405df4408a36403946649f17a0b636d40ca8629d1c450135586f522e81199b570695208ccdaa9eda06f84873a52b82cbb75ae66eacb60ec80ccbec464d0e2c333a348b6b1adecc3ab2981b970e4ba3f18cdd596e9d7af568e36158b5a72a36315232e98aaecda13196d157a61b21092556aaad127474da9caab0da3ac397ca9d1db96ad5040815a4e35d046da1ae8236d0d203e6081d52d3546b0eaca68e9062aa6274c4cabf2cf91974e5550f414a70e74a54e3935d67ce4128259ca74accc1dc9cdb1eaa17666ec6add19577347294d18ab6ce8dad3216772ff4b067ae6f2edca86e655ae9cf91addf755ccb950dd0256c94c9681c9c5e4561f218c6706439729cba89ea55a85334aaf3209d1d4c39729cbac2f554623a9d2d571714ddc49e5ec276a54b8aaae1ccb34f3dfbd2800481adacb158f970dcbb288a90f74c552582d925e9470c978728daa8d826da1a80198ae90fb6e5540970f7977a1ea23b075dde3ba666c7ba9cc1d82199add526db2420a8147dbad15a1bb539eb04c591a3910a8fb758dba9a64d52985262958101f9fd6336cc98a7660f46f54ca6c668aca75c3c9aea07c5726c54ada8e10e16c561078028a10169182470ba3141408075e90ba4363278ec83529bb0a820403a4050135841e51c0888c2d877c5b0f2)
    (by decide +kernel)

theorem part_0_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f89e)
    (by decide +kernel)

theorem part_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
