module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 287 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_124 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e84b172c28fc5dcd306fb16d647b8a167c58cc260f0f560d5851e1e7aa01fbd1eb0a3e37cd4869bc9c70ab6cc700c484965b016ab3093aed7aca19584c2e1ecb819cb9364d4e68cb69c2d73a9ca07cd99a95dc17a7556f705a75b3a38b4273c2932b67271625aa05ab56dd5becd6d0aafb1958dd7e03e550b9ab75a2ef054a4c171a95e30196d605be9e5e85c3b3c591bd8156d605d51d3e135614fb2fb51252cc2d5aa99227696931962f57cb6122ce28f55cc260f0f3ce4671a0a9e519823a2b306275be2af5a6c15fe05566033a262b3e3d59c96b81d6f218072c5697476f6a6a8458bd2eeb984c2e1e7c29c9dc916e0a6f37c504c2e1eaa508b5b83744c575381f16c42d3a4de7caf5d938e155709e24b68526be35cfcaed58b9f14af69c2ea65f91ce74c2d3a6fa46381ec48bae9c76a85cd3badc3b018496da9b2b8f336b56e17b4e595a11a)
    (by decide +kernel)

theorem part_2_3_125 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7d10721e915955e8f39398e19083e0858ad2ebacf4229e0473e383f3bad3dbae5149650b1a1d20e2b2add4d9fc3dc75375c35d592d2574a0131787b2b8315148acaaf0ad49c645bf53b5c0328838224a653c5ee59836fbbd689c263b0f6b105f9e859c554dbf54cc453c6e5f19997f82ac592e2e46f8c668f2abe3658bdca0ded589da11382cb28ad2af0f19996e2d344c46af779cd7e31a0d315abfcdb961818e2b4aa9dc2e09237962a1ace573d8c734aeaaa235516d559c3df8c226230bce146d9bf89230aa8b4eaf9b4cf66eb26235dc657b66fc24ce2ab862bed534bfba253b4c4ac2b3e340baa2f48c36b4404c5e1ea94a1a9d80a9b681d91c06e6ddb12717ad36b37a6f38e1d264af8948ec7c8c6832c5eaf2c555185ee5791b6b72fa20a5fd031795d72323619042c9eab8ebc132b834104045ea79a08cf2f389ae603827058317a9e70b917af859166675695f1485e76231f4837830bcaaf1df469c263b0f2fbe349a62f5de4fb4e45caba2db2c5b3614f98b38bd32ec9bb6b0f285ea5dd54ec68a7a30bd4ac3485cfa61dc8daa5309c63b4c00b35c42af68b14a8338bd45b43f21b436fb8f50a18a8aed5afd29cb75102f515f6ae34abbab5f8bb7697346d4b76818bdca497597bd096a7b0a07d03f652dacfdc4ba912c2c7ecc545e50cb138a95955ae685e818bd2fb31f38904c761ee9b0c82f4aeeed93223)
    (by decide +kernel)

theorem part_2_3_126 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_127 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
