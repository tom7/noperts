module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 170 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4db2a6b66dd4815b2395d7b1612274617c7c4c5945aeb30b7b3846934aea470911d724531de7b144062ca2d34adbaf1611fd91007a41e9ceb993ba0b372472b59e64568d543805cda7ab644c9a577d6f926942aa27195f32cd2a989475c33a10d9e562c9a974287a94d322aa49865bccb34aa042dc4ce0a59a552b84718762d8db9f4e794d2574b4d622cd4a90ca1e568cb34aaa31ba1fab11b32aaa38d6d190da555acfa24b4494a99a3b00a643dd82262d3bab387bcf4713f029a2d5bacec02e5a7cde868b46eb68353c4df2fa23f68b4a3761d8063f1a7b90b1699d716a5cb62bc0b752db49a72bab94e38d1f5dcb702a4464d26a4e6941adac468b5569d69853116516ba7320b2ea8d434296516ba89b9a5c5eb161b8aac6740597a832cdc3762121690493670f05935578717b88a32c5c974ae7080aab7b117747341d3166e48e54567182a5b808667cb72cdc9749624d4d889915546d06b884e573881cb43a64ce4e2ca6e87b796ae13e726cea684ce4574e1e537b60e53495d492eac1d8e699c8ae94db295721898e54b3725d6a17a2675b6a79653495d64a47ab913392a9ad7c6a1b3ccc5925521c4ed0f296c5ddb8958f0c064ce4d2ca9c6d5dac56974c2736d8676ac5935239570ed50341655fae3f37591c5c022536a4b2b5143b6957d4d2d30dd6775084d4aad0)
    (by decide +kernel)

theorem part_2_0_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xa054fa1accf16a5d21e0eb6a0cb18347675f5595b159cc1b5ae6e62708793528a6cc1b96e6269d568ef339b47a6c878b52ea94bb76a8819f2c07b1deb45ab38656e9849e496077d6b9a2d51ddf9be49a712ad0)
    (by decide +kernel)

theorem part_2_0_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x15252e33c50a92b9b420bed164ddbab9a2d3bb1e622af834dd2a15d99e28399d5412b3e50f262528c66aaa6085bb9936edf683456058ad2839ad35c148f14aadc7a071b9f2c60cd68162d61cd2ccf9604e66e1a24b75eb4068ad283ca56c278a5574ad9907149d588008cd75b0709c0a369caef3dcf7a2480f2a98669ca37491d4fae683695589e03ace72a59b531b538a5968d5f8175cad1a5111bc597355cc6d2aad2451b46ec1962d3ba4b2916ce7963035736a58b4e39422a7390755a8569c6e96277d115a355f6921a1f55ed852c9a374442ddd54d0712a9367c55bd8ac6d50ea60838b52595a62a63f0dbb90b368dc873e6b74c86d2a90173884)
    (by decide +kernel)

theorem part_2_0_75 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
