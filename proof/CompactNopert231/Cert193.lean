module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 193 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_160 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c751722cdaaacf76f528569d5b24f09a51aae1a88bd9b16ad1b3315d70bfe5e5739b4c57422f4e2af7a0da554b44fc3e4836955738b7a31b52ab6be644cc1b4620ba68b5ec7ce3842cda975b730d655966d2aa8e0c372f3c3166d55867da0813e6be9525fb4d050bb19276601c859b554dc61e0b0cd36aa44ac5234daa9367f5801c52cdaab4be374e6d3955aa96d499836946174c5c4bf3464d83cc3b3d6d3b7bb4a310657f153a511a20abe91fce73405524fa43cf4a7a066f43b1c3bb0f4e51a2de04d9b0184f6a432a2d9e597220859b5559c74832cdcaaa114d70dd1a6cfc50a07af832e7005815c401229b9ac2dc34fe62d4)
    (by decide +kernel)

theorem part_2_0_161 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x39026395511dd39cda9259929f305ed59cb6b64701c50535a9baccb2033da728650cc5399b2de488f02cb280cb6942096172ecb00c295ed557fc6f4e46acaa94c4b8b87bd34afdad44a77b4a09527189e658c2f695d873ae6e657b5524fb4a1f9a6a35e50bb1de744de056b683770b9955c1a575825b58cad5aa5f9b3269caab5f197b391a72ab08)
    (by decide +kernel)

theorem part_2_0_162 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x39f5e8dc09bad7f3d9abb993807fc162e30e55bb07632cdcab2567b1f7b374b8be4f474da628ed70e12ccd21e61f7a06717d4b368dd650a0ebb8c659c4cea124a4bd0bcbbdaad2a9a716965600428362abdd8aa1b3a662baeafdabaac73698aeb89dbff9755cdcd311d70af536b0defdb6da543667356524ae2dab762f758de8ac0ae69ca495c3af58383cdd5aee2c69c1aeb92e0bace4cd0b0735d88d0f26d350e99372d01a7486c3ea0ce69c92a85facbd399da51bacc6cf234daaa695cfecd08d3ab1c408497497d806e326ea6779f734e502caeaa6ef18f2ff8170c7330986f2820c5940611602c869c15883eeb88b8f3d8a96716bb11)
    (by decide +kernel)

theorem part_2_0_163 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 12288⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x189d549e259a65a4de7156e024dda01dcf39481b56f11a63e1f71b8ed7249845cc021ee69c9297b7b71df489e273c1d3def2dee7d565feff0dc8c652d1a0018e83da525a9aa428968b9dacfab7e1049ece74c38c620d3f280166192c00a7b9a72903aa0b3fa208b6915491a20cc2d847dcf526dc11ab3bacb9a63c3036f6726932bbe0d2baa16c9eba826d1aae686d1cebc391cd3965732f9e6db9ba82bd4f756595f008734e524a9465b299a1a71cd7dc18710a9c8f734f2b5b384769552ddda5801e6fc56190b160e6ba5b13f8cda732a53aca7f1b04a97d7d4b7391a72ba5db5b10c8d3aa548d622bdaaa8c5c3b58e2f2aadcdb63ce8f51a10315e76cd8bcc59494efe91c5e554b4c4b36aa5a)
    (by decide +kernel)

end CompactNopert231

end
