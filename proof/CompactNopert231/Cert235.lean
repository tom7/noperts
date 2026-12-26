module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 235 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_67 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x260f0f240bee72c1962f5bae71469e2742ce28fbdf3abb467c87735bb68abb63466f59655104c2e1e515b338498bd6d3099c2877b1e22c5e96ba1b35ae36eda0acb3396b8a6b820d4170aeb77119bd692d5c11bcdad0ae0eeaf42ce2b6bc48d22013098799a7c98942cdc937f19ea15cee9ccb36ada603e8a365375b99b89a962e3baea40ec06acd42cdab7620984c3cc8ba49eadfa5b9398b8c91bb4f0c99258b9619539e47ad95d897ed5ab395a726c5a01894b60b57759d2b98c76948089d08d10d9852f7a26a3986d9c2d595a7ebace272130987937b1fe497525cb36a4ce2666ad81670f52472fbe052ce2d5ca8e5b654cb15a4fed98afc44569d26d3eb15e07437a59ab2aa8e76445e3b9e2052c5ab69d14e4c6f63a456ac2d335d1c4e04)
    (by decide +kernel)

theorem part_2_2_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x95576e5819b4523478f2cd586d435812bc042df50096c65e5115a4c3951ca76f71cd1138dd996c778c52f5caa8677898a375c493862a76ca38a52e51de3b0197e191c20e2b4bae32b6c28986ae8b42d35e6573ab15946ebac17f3e0ca6e78946ac2111138a9823457ec68ac6ea8805cb8518da8478dce63820185f02cd3799eab2644da71cb18aeea659b5559b5ebf7ef66abc0cd9c4aea1a8b65c9632b4e374dba322b4eaa8d37a9012341f2d27661cda56bffab2f706392963a0ee568f434e2d28ed531bc9fdb5f77ab95d23cf6957e18422ba2ce2d3c5c0759db3aa4d39552b613b4aaa884)
    (by decide +kernel)

theorem part_2_2_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

theorem part_2_2_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130b87b9a5de8e2b2ab02345c6be13c8955a2f395af4be7921ed4cf52eb08110f6568b9672ca965b6d8cb17aae20989c3ce2da1162f55fc88f6acc07f09fc44da1a337b8b272b630b39aa4f8944eb8804c2e1e6ae67882d859e962e395d717b68bbb17a885ee376c5656bc2ab47ef92b2b68f7ed80c49b96ea31a03530bd463f2e73b20b16add297c5a961d42285734eea8706aad582c56ad5aea82d66089ef55ab315d8a1afb84569d5b773f441abb234e603ace9990ed4606ac8eb4a2fa101a74b82e4c3388ed02aa46accfb0ccb1c2adcc945c67c5c50cbc28ab726272e438d9cb285d8f2da105cb5634131387930f3da1162e5b9d4d91686533271c2052c5cb7382ce8bed278d95ce329270136e500e58b9669536bc2fb656b624b187e2e1403962e6ae4e5fac3b805d6c14b70295ab339d42745a7d80d7d380914cf576c5657550a6f50babe8d82caec65624c60be4cf0eb807245cb75a8280e25724fe47c4a1756e46aee40c56a73d1a3153cf43a773b2380c069cce7dc9c59b213a219a751f6f8b898ef3b71fe268019e156400823182e4bbf71d201ccb4c9954d82cc520354a365caec0db1529da5039d22759641555060c48ba192b56728255170b7e8c2e5a9fd73884)
    (by decide +kernel)

end CompactNopert231

end
