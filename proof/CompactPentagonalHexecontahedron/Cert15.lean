module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 15 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 14336, 16384, 16384, 20480, 14336, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb6d519467452d13f47ebc09748413ae9c8f0ba0996555a539cea621d8aba12a8508840a69d839eecad8952a6e5ba66eb8a77ea30ac0bab96ec1322e65dd2b0ae9bd94dec915ba2eab28c41ea920996ad5c05899aeb404ea013a56a9cdc6cf49c509150ab824eb45f2e0846d712d07321a3b046ace74ae52a03e9f783572c4aa7c3b99622b96e95122c68f333d34c40fae5433d1c9f41b19e070fbb16fc952aec4b68cd817d5495124051116e5ec6cd45eb13efebd339e9cd32aec3962a8bdb16c42e134bc8c8d28c30c7c5cee44ef5cd10dc62f93672aec4d7eccb89d5177b6665a883cb407d8eb3bbb15a76361b62972a25d1499156e3a93178aad51b9c7a8a00ac4abbebb1e47e66910aec392e4e55097dc2e3f9a89b019b0479516290e59aa425e55b6cd795143d7553dcab02c736b9a6045434d5390eac73ad4eb23ab14e9792124f6cce1e0aa2e2659599aeb7405c68a8936c41561e545b)
    (by decide +kernel)

theorem part_0_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 24576, 14336, 16384, 16384, 20480, 14336, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xfe520424dbe47324da8295857ce50edd7aa0528dc8482344785a8980af58d37086704ad50975d9392632d52b1c3376b3475d50604e9733c9ee6c01482c29d2f8ee5071ad744b4cd594af7aa8e09056c1d07dbd4364cca095090eeb8a8f39d2102aea84bb22d2ac80e4f40d5e08274c5b5f41d49d7541813b30121f2c0a1ab8255e9ef7b231a4501090e19d669060e6a2ea446f853b474a2746b91181375e1c34a2e21208d04cabd57de159662a83103cb6e24302b48ac81466cc9a941617f2739132c38275b90fa5499bc84372d7541813b234970a206ae095299)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
