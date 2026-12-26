module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 223 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_21 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4f3c192d02af6e8c532c9e92865516ac8b17aa469a0c715a6752d98b1525d70260c1653162f28528937dab17693d2846a17a8ad4029d1bc5c271429445cff02b06970555ce105fb0eaad3850d9e86edb73464d518b6c0985059462d4e6f72c3e84e6aa957a1a2f514310079cc560a6c52ab2a2255af19c4b6852156cf9f5905a955c728598a977683e6f0d8d1509d098405918f68ce2545616829b2a2e79e48988520e6ce3810d2ad564a49f9a602b5b9e201d31698328a23666ed8d9132695d54bc7a9839fb4935266679ce5ee4baafc68b30295a313ae146cc32b8e795e85cad5328b4d2b8090505a0fa199146986ab502b9e543c519a293ba52bd946792518ee32506c2c638fba7a548b7b578a74c4e31431175a22d0c75303eb4512deaa65139a51717cc33452accf2fb6f8ec8249251ba682862f226234a5f4e884613080b2)
    (by decide +kernel)

theorem part_2_2_22 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x35dbb5c50b152a0b9b349b55645c5456a428cfb6ccd3bebac69f0c12765395f43d985eb2e17cbca8b546106a9deb338130a0b2661995c1ed9206292b9067cb438f2658a948cb864a9e3698cb15a9d5b8fbc592c7a1a2a0bae05ce9272a5403c34ba9533c8baa2910651cc887cd1310aadb3a1e44b49a651339237c82624165054414a57d6c02e33e3bc56a0b523359d7ab20b5494c9a2da6b5e4c561131509a8eb9762397451348968c4ec66db0aa6f6c315b75951305c84a3792a9d611e4cd38549865e8b927387a0a2a57ffd930e2912ac2624164e529996b9746a2c89934629631105d2616a6d64c42aa52f3518a29557710c5274a5af937af231461644e43fef9c7ac1393004a65130a549a1daa656e5a9532889d5cab020cc0b148d484f390473ddb33c52ab65ac4989d2926c9a172dcc714a52cda1d6209cb126a41ed64ca2774293323960c71499d9990a1de907149cae4dd9c53a907770669c52e43368846130e0b2)
    (by decide +kernel)

theorem part_2_2_23 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
