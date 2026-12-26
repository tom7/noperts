module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 35 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c3cae5879c2d894c0cf05b13821e7808bac9455042c329c60919ded9d1b9955e69fa4d8f09bd49ccd8af35d4be109185143da82270438677438ba722a769362950eea81634a00166b463bbe8d9f137754d24a05d3114ef788dab240451a85a42809ab4c962edc46333e3b0b68c4cbbfe0638a9e1fc60318cba1629dcd218bb6f1cecd8ec2dd3132ec54000b359afbb01857d0e4b97b422b4394ad500964d124d7f35683e1ab14e88ddb293952d8b22f7872ea8d8b754220059ad6dcb9360866c4556ff5c8454ce681e6c12aec9864160d36ac021b4060242896d7cb72a91066ab54543da8dea564c32116abd36d6e88846532a49e70f0dd1574aefd88d0ca86aad8977832afc3aaf64dc86c4a566b9565d27d4c3c354abb0438635ae2cd099a75590c32aae64d15abf6ad10d8950dd4229002a80016672643c16c4808b42c9a062ee5103a01601cf981b3e0b99c4d9980161c33a2cde30cf14c38b0c01ce0bec4f9a89c0b62711f23cca)
    (by decide +kernel)

theorem part_0_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_75 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
