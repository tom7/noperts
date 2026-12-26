module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 69 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_294 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22656, 22720, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x622179acb6c7d51ade89075fb03792b852d6c790617639b4648b19c55c7bbf2cc592f20c2ef15a17451adbd7738eb96d1fc8dd8de40ba443f08b660068ecb8abb9baf5c16f20c2e9e833482f1aad2f9f7a121568d6b5ce730f20c2ec50b2be683c529c52f646d0dc8de40ba54bb6af10a897d7d304d5f54a9e4185d4ce2913662a366c7a377906175a2332d02cad9a4d3bd4f21e4185d10d2a05a3bf2d4590ec3581485e41bbeace4c6255b6c5bc22765cdf682f20dd5d79fd16acd62b84e353d2748de40ba09fdee0db1a2cf1d167906176738524c48b4e68d9b4cd208f185d68b60ed973588604457e76e61a3648b71e4185d4d9c076be39960e6c86d5b30992b790617539a726345ecee6c6679061776a129625d475ae5cd5cf685241ac8f185d44141fe6b5f10ead0d60af66d6565dbc830bb35f258cf68704a01426ce5990bc8375a)
    (by decide +kernel)

theorem part_0_0_295 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22720, 22784, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20bb07e3895e40ab0992d8ea76136e363cf90b10686f205d774ca331588635eb1e87c3c830bbd74753160ad16b2e16984d22e27617906ea265e757a0714dabf583ea7a9d4f20c2e9c5ca40dbe8de2ae44b6193527063960de40ba0e5c9701d5914166e2a890f20c2ec772648c622877237a2418825e4185d6a1b4182a74681902328a36e90bc837579dc6b64c9b1ac127a711d97906175e3878efdd42f22ab738ed88470d46be22aaaa85a9e4185d49fbb227ccb3ed18340ef20c2eb3b50dfb575e6e6671ae7994b6e88f185d61e9ea4a06dd413b484cc3c830ba9fb9207acb3ed18340ef20c2eb2c2fa71524a00db34fa9d34809976f20c2e81a607dcd9ed8b6b934ec012eebdf637902e845e99ca89684e1ab759d43c830bb1a62a2b9cd6715a5b3c830bad1842bcd0f195456230dbbc05e41bbeacd9460464cd1bf383aa929e88f185dcc406960738f74a090723c6176611c1553794e2aca623c6175a7368c916358ab8f77e598b25e4185de299da6d2bf4f969385940de40bab9f055f22ad2d708bd5c89cbc830ba12ccb1cf48da799db1b5e6a979061765accc4b5cb8e42e7a1c8608f185d688eb9015ca7c4be5bd5c96c0de40bbd842aea2db2cdf5d2ee478c2e852feebcccf6168e44ae55325e4185d31400e3ff93ff4b49b5f1a4f4fb4793cdbe423b06fb77f995ab808d5becab4fbda418836b)
    (by decide +kernel)

theorem part_0_0_296 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22656, 22784, 16400, 16416, 16368, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x105d83f1c4af2055)
    (by decide +kernel)

theorem part_0_0_297 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x201d2f0ee6660bc8ae22179bb50af7d6efc02affb3fdee41d30d2583acd38cc6ffa37b48197110bcdc442f36abf88175ad8019ffd7fedf5987220e07e0215c82af44f69032e4333e819b0db39acb29c1c91a0bc8376009c40aae927dc7b93724f6d505e413a42ee360db1a2cf1d16790617445507f10de1559c61d10cddb0cc166e193405e41ba23)
    (by decide +kernel)

end CompactNopert231

end
