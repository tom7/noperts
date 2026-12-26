module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 25 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x984c3cda9dd0ba0a19a52f06cabf04b4e8619b52eb5a88a695523736417a5571c40984c3cb6bc896c12d40bd6a74275b20ad29b298df67a930ebdc24a992c2ebb2a329d70c90315a5d8deaebb78903aeea513392c32d3e40525a5571e1c66ecb1ce8b5d931185d9999817a731c52174c4e230984c3c2ba9d1756a99852ff233934a38c917a556130b87b974323ad9f07241cebfac092ab0cce66928412bc3559433eb54c39c0e6c156c06ea73ce4b4949696a376a0e4d9b6a09ac8e95026170f3a2d953d12b9f7287d41e11566bc4e292922ee739fa6ae55920c5759c524756bc5338aae468ab11e66d9bd627b1350c4cc2aacdde299c42ec47c9b630a30e63c7582c34d692825444b40eb46d644ce447700b884dca12d99343a7b125248e83577dc354c0ab87a8f3f3cf9bcaa82714bab6bcca73bbb44cc6076351c40984c3cb68315a556dbe5631c5297c9f27e97c9311aaf5d090e29554711a)
    (by decide +kernel)

theorem part_0_0_103 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x131987a6b9b23c52abf18c35b064d07149dd5a5b4c78a452757a1b72d4231419c5271ba84)
    (by decide +kernel)

theorem part_0_0_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5d837c6b5dc3852d813485df8bafb856102a4b73624cc0afe5d9c9714d405604c5e1e5d6dd7b1ac102bd81b7f2e56728ad20b5b4ef5ec76797d55ce2074442bada3a14b22a5103ad196015048c29195932185d65f2827aa34c8617440516cb470f0327b654c6075b6ea5261e0a2d55486074196cc30b693476e304df013556f25246094589307eeb4e1565daa0025de97ed32501d0226bab0e7917202cd0d92b2338d7102df5717edc609ec55c00ab8dc4080f5ab138c901eb55ea4f302ae2658c0ac08c160bfe2c35815844c8059b3d27c0d31d1c9125ab1246059b000f3567dba333157242aebf15eb395e5128e4b43b0adba8166c9000b35a3200166b44966c8bd35c80a872bda1f1b794e200a6d0402cba485c92304ad42b8a41eb36e19f22e0918256a144de299c55827ae0aaf80f67385a59c60b4cbce7c8de3959ea0e33485d815306d82b18714aaa3)
    (by decide +kernel)

theorem part_0_0_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6d4db2699c550fcf092302b026370f0ae26b45d9aa7103a4bacbd13edbcec11c8a9944609466646a8715328aa146c9867d8631c5697b95b323d0154616c2264303adbeff31307b34282491bb0216d5be80180720c96b1df802f9d4253258c12a4f367332413d4a990c0ec1a980cae2012355b7a3f672e096751c920758ce98dd15bce1213022adcb44e213258c1281d929442d22b0543579a1b1cc6a02bc9908bb2012354191302b0fb86a80c0eb9058f92bc904f42aa0303ae2)
    (by decide +kernel)

theorem part_0_0_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
