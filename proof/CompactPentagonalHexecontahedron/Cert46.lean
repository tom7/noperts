module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 46 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8795c70f385b1299389e0b6253033ce16c4e20782d89c10f3b85b17821e4b431c472fd9d4f8aaf608db76d879d88aaa6512e989977c08b82d8410937821e4a2f8ac3104af043c91f2b9348a676ad8625413a940232ee16c560879caf80ed44146ccabc2236321216ff21acd9c09b14aa09931404d682790779c420537881ec87a49b5025532ad336decc660e1ac68b5e1b198ad189396963d88ccc514ad77b4da8deb046a4a539a356c7cc3f3dc496d9986e98859626c2b69cdb4087e65865450175a8e22df69451502a893f1022422b8c931665619b5627084dd693a2d5150cd95743ecab54c42a19502ea88bec20849b9a7b1317e0959b939cd52162027ec02bab0e5c9f6433615abb6a12a726ac405615917642759fa861c51c846742905267db07e0b53f565ca82953665b8ba941ae082420202ebb1d692e9c3b57d4274acbad33d94159d0dfba961447ec5d4037322343606caba319cd8a0621e1e9d6ddcabf606dd3432b9e11f992aac3d8531c336555bdbd882b022ae1c9cbaa6dcaf93ae84eace5684d47a12df51887514caadb8142d41028ca)
    (by decide +kernel)

theorem part_0_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
