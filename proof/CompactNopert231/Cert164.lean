module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 164 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_48 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf1bca2cc2dc8371caeb578b9da54d931c0e87d63a9ced9d3698a3b40f17d8cad1aa5782d39b016a48d353615d0264c80ce69c8294aa799da6cf0ea5208d389531e15d69b6e99e2e2a03315e01dcd39892cfd2555302b4e55628532f9448cf2815cd289d312b61b156707948d38dd50d59b56bfbed02b4a313b0c629d6931b4aab4f3ab5f294106d209d8c970771ca6aa6052cda674cc07bb0a35a8d998ae9a7fb998da554c098b0592b9aa71966d550fea21b4aa988a7a7670714ae1aa2279916635501e94c81b039f5d1ee927de1aecdc9cb38b4c3b4189c96c22cdc6751da1108cdee9fea419f31c7deae24e201f31de24f9eeacb38c0c3b444a157dc375d7f74c74286ccb0346734c520ed61f7a6a43c2e715ae399dcd97b5369c6a98e83ccfab48d434dcd75edfb54da732b14609f4731b4aab37464369558c070f2de65c3dcedbed4d3940b29778c9dac7cf9bbd94fee31a50696502ecc3466935568849ec86b0e484da67603aba41966d56272198f91134b86134eab29889ed54b0db63185a355b329ad6149bd1a7285d616cdbbd02d3aa536ed845f9c391ab395d6d2fe7369caab6001a4d98fe64b7ec76944e947e8eba5ec2e755a7285d6e44)
    (by decide +kernel)

theorem part_2_0_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xa3e148c2ace4f55d19ab5151181d730baf7e87685cd17970286275375bb004a050b5690bd9cb569b77205424826fb5560616c1f6935131437584c202c9a7347c291855747f094302adc36d26a28405533f6480573cd15f714370bd476c7eacd0b7725ec192c3aa9a20ba130c0b274b2a5b8d5a4024e396cba264ff813d8a0cada72e1c8)
    (by decide +kernel)

theorem part_2_0_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 0, 8192, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x21725db45a93965960cda974b9842f4ab18796a1c81cb5bce3495b348832b909840591a5f01aafad3d931733e0305ed48a317dace6251d3d5de0a2371533105d107f09230ab19d6974c334ab2e6219a554e34c6ec933185d95eaa331a42aa8ee88c0151d35f4092a9c536a5d5da7a625985caeda9e513da90cb318a80bc978ad1e827b52195319a54b88e3704f176451aacfb654d485369589ed4865a67ccc46b49f40acc27b52ea6e5cc523d093312af4c45c0b5eca51e18394751fa4613d89186d8c26101649b8)
    (by decide +kernel)

end CompactNopert231

end
