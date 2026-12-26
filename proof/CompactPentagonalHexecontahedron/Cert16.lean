module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 16 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c3a64e479dddff42d20a2812b08840a6c603ca865b25291e28119910aec18acc62e98466442babe7e105261154a25c4b642aa119bc309accc8ba6fde991697bc42b999cb6815d0f06f8dafd7060e6e2b4541cef44c65b45627dd85168ce5b454efb88285559cb68a93b386e25e5692d9aa9d912a6ce5b4571844d99a37d3092d2f12ece5b45473889b3371844d99b551683424b8acd5d2f3ca5bf72a9dee9dccb2b196fd5642cdaa21883e1b548e7b225fcb686dd3fb299521399fcb42a99c3514326d18aa40f850b4363d616885d1aa2c4d0b4360e09c933500be749339619586865a13666a6f6cd12197155462d16b0dcb422aa65ceee41a45bf122b43645d9c66ba362d09aac3ec8d8e29302aaa738d1ab6e120cb7455d935e3a8761329e59998c1745dd69366e21208d39358848402aa74330814d3e95906b75584a122aba09040a69ded7a3b518596d10bab95bc2f28d8403eea48a74a56df848eb4625cf8ae9089b5af3573933aba96ad54d387e64c10935e11ee4410935e11e99939010934090c9940ef0850868203ce76b990526295dad0e37710192e8ec5e09902ed6eb1260b4ab3acab429382e9881953b0408a366113238d546a6119855421133ab3df26e6da5bca665ba62e85b16042c885b14042c9c602d8902168880b61f1033d185b0ef8b0b2)
    (by decide +kernel)

theorem part_0_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b18f8b61e)
    (by decide +kernel)

theorem part_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 8192, 12288, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c7610782d8e1016a9ea4735922cad618b0201d0b63b083cbe6531b90b140403a02d8ec20f207bebb3832a1abea3b4fc4e4f4950c58a7464bcc49cab62d7720b2e104f6c556e395650b1401dd3a349b9b2a24a162803a815074504c9757e76e97696099153305a0674fafeab4ec28f825d546cd68ba6fb70f72f0ae0254154e81336600f89242196d775c02a6c2883295190d2dbc6365e3dcf96b8bf380b7047ba9ede5bbe3565b9ca870458a97bb6ab5d7a6762923796543822c54b09e32a0c5ca86ae5b5b19ca862d50f6ef1e0e54316bc405b1df1e8c04116ab4203d9c51e7b010db658638c5c51eb9ef685c1c40aa6e53c6163c02f29d1a1f051c)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
