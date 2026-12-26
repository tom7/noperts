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
    0x260f0f240bee72c1962f5bae71469e2742ce28fbdf3abb467c87735bb68abb63466f59655104c2e1e515b338498bd6d3099c2877b1e22c5e96ba1b35ae36eda0acb3396b8a6b820d4170aeb77119bd692d5c11bced332ce1f4caea96717b5d17d22013098799a7c98942cdc937f19ea15cee9ccb36ada603e8a365375b99b89a962e3baea40ec06acd42cdab7620984c3cc8ba49eadfa5b9398b8c91bb4f0c99258b9619539e47ad95d897ed5ab395a726c5a01894b60b57759d2b98c76948089d08d10d9852f7a26a3986d9c2d595a7ebace272130987937b1fe497525cb36a4ce2666ad81670f52472fbe052ce2d5ca8e5b654cb15a4fed98afc44569d26d3eb15e07437a59ab2aa8e76445e3b9e2052c5ab69d14e4c6f63a456ac2d335d1c4e04)
    (by decide +kernel)

theorem part_2_2_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x86b42cb4d9b222347d02b561b50d604af010b7d4025b19794456930e54729dbdc73444e37665b1de314bd72aa19de2628dd7124e18a9db28e294b94778ec065f86470838ad2eb851b588714aba2d0b4d7995ceac5651baeb05fcf8329b9e251ab084444e2a608d15fb1a2b1baa20172e14636a11e37398e080617c0b34de67aac991369c72c62bba9966d5566d7afdfbd9aaf0336712ba86a2d97258cad38dd36e8c8ad3aaa34dea4048d07cb49d9873695affeacbdc18e4a58e83b95a3d0d38b4a3b54c6f27f6d7ddeae5748f3da55f86108ae8b38b4f1701d664ee2369552b613b4aaa884)
    (by decide +kernel)

theorem part_2_2_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

theorem part_2_2_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c2e1ee6977a38acaac08d171af84f225568bce56bd2f9e487b533d4bac20443d95a2e59cb2a596db632c5eab8826270f38b68458bd57f223dab301fc27f1136868cdee2c9cad8293fe0cb17a9e37ce20130b879ab99e20b6167a58b8e575c5eda2eec5ea217b8ddb1595af0aad1fbe4acada3dfb603126e5ba8c680d4c2f518fcb9cec82c5ab74a5f16a587508a15cd3baa1c1aab560b15ab56baa0b598227bd56acc576286bee115a756ddcfd106aec8d3980eb3f56216acaeb4a2fa101a74b82e4c3388ed02aa46accfb0ccb1c2adcc945c67c5c50cbc28ab726272e438d9cb285d8f2da105cb5634131387930f3da1162e5b9d4d91686533271c2052c5cb7382ce8bed278d95ce329270136e500e58b9669536bc2fb656b624b187e2e1403962e6ae4e5fac3b805d6c14b70295ab339d42745a7d80d7d380914cf576c5657550a6f50babe8d82caec65624c60be4cf0eb807245cb75a8280e25724fe47c4a1756e46aee40c56a73d1a3153cf43a773b2380c069cce7dc9c59b213a219a751f6f8b898ef3b71fe268019e156400823182e4bbf71d201ccb4c9954d82cc520354a365caec0db1529da5039d22759641555060c48ba192b56728255170b7e8c2e5a9fd73884)
    (by decide +kernel)

end CompactNopert231

end
