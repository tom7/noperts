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

theorem part_2_0_159 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x71d45c8b36aab3ddbd4a15a756c93c26946ab86a22f66c5ab46ccc575c2ff9795ce6d315d08bd38abde8369552d13f0f920da555ce2de8c6d4abb94bebff06d28c2e9a2d7b1f38e10b36a5d6dcc3595659b4aaa3830dcbcf0c59b556191b33b331ae283e3cc19b4aec649d98072166d553718782c334daa97c8aa7369cca9367f5801c52cdaab4be374e6d3955b63ced84d28c4e98b897e68c9b0798767ada76f7694620cafe2a74a2344157d23f9ce680aa49f4879e94f40cde87636dcb007ff88c0a27b50ea2d9e597220859b5559c74832cdca9c643966b12d8d086953ae8c2805268d00a04f601029b9ac29352d4)
    (by decide +kernel)

theorem part_2_0_160 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x39026395511dd39cda9259929f305ed59cb6b64701c50535a9baccb2033da7286505a46678bde9d9c9edd76cc07b56296172ecb00c295ed557fc6f4e46acaa94c4b8b87bd34afdad44a77b4a095d1ff96908ded081d873ae6e657b5524fb4a1f9a6a35e50bb1de744de056b683770b9955c1a575825b58cad5aa5f9b3269caab5f197b391a72ab08)
    (by decide +kernel)

theorem part_2_0_161 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x39f5e8dc09bad7f3d9abb993807fc162e30e55bb07632cdcab2567b1f7b374b8be4f474da628ed70e12ccd21e61f7a06717d4b368dd650a0ebb8c659c4cead2e4f32f6173392cf2ca6d3165600428362abdd8aa1b3a662baeafdabaac73698aeb89dbff9755cdcd311d70af536b0defdb6da543667356524a91eb9645fdeed0c18ee699d70ebd60e0f3756bb8b1a706bae8e538e906683daec46879369a874c9b9680d3a4361f506734e49542fd65e9cced28dd6636791a6d5534ae7f668469d58e20424ba4bec0371937533bcfb9a7281657553778c797fc0b8639984c37941062ca0308b016434e0ac7a67ddaeed9a4da623b11)
    (by decide +kernel)

theorem part_2_0_162 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 12288⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xdc94a9e55247861571008d3ca010e39881956f11a63e1f71b8ed7249845cc021ee69c9297b7b71df489e273c1d3def2dee7d565feff0dc8c652d1a0018e83da525a9aa428968b9dacfab7e1049ece74c38c620d3f280166192c00a7b9a72903aa0b3fa208b6915491a20cc2d847dcf526dc11ab3bacbe037d3ee2b23d3a73b58390600474bc1c005962f692550b64f5d41368d5734368e75e1c8e69cb2b997cf36dcdd415ea7bab2caf80439a729254a32d94cd0d38e6bee0c38854e47b9a79553d78fd20c6d391d2ddda5801e6fc56190b160e6ba5b13f8cda732a53aca7f1b04a97d7d4b7391a72ba5db5b10c8d3aa548d622bdaaa8c5c3b58e2f2aadcdb63ce8f51a10315e76cd8bcc59494efe91c5e554b4c4b36aa5a)
    (by decide +kernel)

end CompactNopert231

end
