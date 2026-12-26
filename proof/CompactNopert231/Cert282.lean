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
    0x4c5e1ecf0736520758a14b1729df8a304c5e1e098bc3d95c1ceeb20d40b945779ef9e357e009d9034297c6cbb7485ec40642f724b2c61e700b531e00c06d75eb757804166e4865c32195c1d0aa162e4bb0b566c1ea8797642c5ee76ed932342d5091718af30985ccbaaad1c3c5003ccfd5f91e5998c4962e506560abc564037fd962a315d86279b62ec821a2e57dae098bc3c424e85b096b0a661a26285d7268c10b6e2e77f19a78a8c174a7489433f930b46c56577aaef4859c58630b5667982e2aa2d73943ba7ba05a2b305dc35775c63017c4a4c68b56e9fd63b54073f21a2d5bb0d2daa0b6d90915984eb72453dc005b0462de0cb53d13a3ca692865ba61800a9bfb5fe3ba7945257614998b7da2c525567152d005ac4a9ed7714f5eb228a57ad52283456a286d8d384c761e61f5c82f6aec6dbd23368d6d0aedb673ab64e3bd02d52bd332105c654263b0f04c761eb4267e4ad30b92576de98996f8c31515d09671484189958f4d995ec40c4caaafba43cb43352b15982ec94bd466a3c63cddf736a68b561976f856d0ab234b381d20c52bb2367883876c838a4c5761ef380c74b76435d4e2c56628659a2af80eb0a18ad768be8c8)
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
    0x26170f04c2e1e6b4f964cc1986ea15279a8a175733a8e1ee6accccb9c2962f72a5e356b5d50b152ae7b84c7129c925755e3a28a4aac6826270f41731762880d197a75063305ee51a4f14ade91b76efa659c94ed0cdc401a5683f4c1ee22dee79e3005a2c7c00d23939ac18fc121259ca2f7283eedb6340c91aa512b9c4d8c6cc5b7daa203c9981bbbc6c17b56a93f02b3c9414370493f2a17b54ee71e24a68552b9a69e1de8cb1729df9967d32c54a9cebe31497c5c3bb8230a8536c3345ab514369d2c82648324387f121a7b940ffaa86380fa5c56a306531cfa209b9d1332aa9c59949255632780d0c9149958d0c2b5f6269259513b26bc465c5a20c5dcdbd530ed0f46bc193f046a18b56a9746338ce5d888b8a82e93d3ae7d9346b2a648ad4614af66eda1a8cd71689d88b36918acc274ee3b28aceac626b91356153f9b5992b38b4a801bd960c5ab77eb8c9f01c72828b56ebe1ba7684b6882ec46415a563ac42c4d340b159cc196cc7c16a0c72818b56e71b68c4d9481b569629374ce054c9a5145c815af620453e56b075149a56b86eb30989c3cc2d6d58a15c153e8f9aa165dba594f1efde9dca289cf1b3920ca9b585238c14bd48d8d6c0628ecba7950ab38ab290f60c5cd51ad59ad0271dcb9595d63aa68bdc193cace7be67965772245aa33a73c839330e866fc014f052315581a598e20f2cc5ed59836c423)
    (by decide +kernel)

theorem part_2_3_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

end CompactNopert231

end
