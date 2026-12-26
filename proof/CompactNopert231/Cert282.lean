module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 282 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_103 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f67839b2903ac50a58b94efc518262f0f04c5e1ecae0e775906a05ca2bbcf7cf1abf004ec81a14be365dba42f6203217b9259630f3805a98f006036baf5babc020b372432e190cae0e8550b1725d85ab360f543cbb2162f73b76c991a16a848b8c57984c2e65d5568e1e2801e67eafc8f2ccc624b172832b055e2b201bfecb1518aec313cdb176410d172bed704c5e1e212742d84b585330d13142eb9346085b7173bf8cd3c5460ba5379583c4605730d56f705df4859c58630b5667982e2aa2d73943ba7ba05a2b305dc35775c63017c4a4c68b56e9fd63b54073f21a2d5bb0d2daa0b6d90915984eb72453dc005b0462de0cb53d13a3ca692865ba61800a9bfb5fe3ba7945257614998b7da2c525567152d005ac4a9ed7714f5eb228a57ad52283456a286d8d384c761e61f5c82f6aec6dbd23368d6d0aedb673ab64e3bd02d52bd332105c654263b0f04c761eb4267e4ad30b92576de98996f8c31515d09671484189958f4d995ec40c4caaafba43cb43352b15982ec94bd466a3c63cddf736a68b561976f856d0ab234b381d20c52bb2367883876c838a4c5761ef380c74b76435d4e2c56628659a2af80eb0a18ad768be8c8)
    (by decide +kernel)

theorem part_2_3_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c2e1e0985c3cd69f2c998330dd42a4f35142eae6751c3dcd5999973852c5ee54bc6ad6baa162a55cf7098e253924aeabc745149558d04c4e1e82e62ec5101a32f4ea0c660bdca349e295b8a8ce5742cdcad0cdc401a5683f4c1ee22dee79e3005a2c7c00d23939ac18fc121259ca2f7283eece06b3c0a0d232515d31b316df6a880f26606eef1b05ed5aa4fc0acf25050dc124fca85ed53b9c78929a154ae69a7877a32c5ca77e659f4cb152a73af8c525f170eee08c2a14db0cd16ad450da74b209920c90e1fc4869ee503feaa18e03e9715a8c194c73e8826e744ccaaa71665249558c9e03432452656343297207318e418294c25abe21d71688317a559aa61da1e8d78327e08d4316ad52e8c6719cbb11171505d27a75cfb268d654c915a8c295ecddb43519ae2d13b1166d2315984e9dc765159d58c4d7226ac2a7f36b3256716950037b2c18b56efd7193e038e50516add7c374ed096d105d88c82b4ac7588589a68162b39832d98f82d418e50316adce36d189b29036ad2c526e99c0a9934a28b902b5ec408a7cad60ea2934ad70dd66131387960ab72840b8aa71519aa165dba594f1efde9dca289cf1b3920ca9b585238c14bd48d8d6c0628ecba7950ab38ab290f60c5cd51ad59ad0271dcb9595d63aa68bdc193cace7be67965772245aa33a73c839330e866fc014f052315581a598e20f2cc5ed59836c423)
    (by decide +kernel)

theorem part_2_3_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

end CompactNopert231

end
