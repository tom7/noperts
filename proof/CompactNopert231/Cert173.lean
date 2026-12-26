module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 173 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x8b5e4637c4aa84c5e1e7b4cb735480ab4f4a1ad95c124a495d69feae121b6b0f2aa512bcf77ce4a9b616eda5c925a0aeb2a3b33df29457226b38942e8efc2eb84394baa59ca2e8ceeaa98665561f2650e6a0aba6ef5f0f0046f3285561608179a481c4573ec0b93967255a18b78032ce4aa147e0e6539dbbe6154178cb660c5affa7f23f9a444eda80069b1dd4d517fc4bba8039393cc50daf44f9162f54b0b9147450b34ab051c3e4f42ce2ad4b5407ebe023ccc55434f48feabcf23d0574bab3924a195badfd158e69fc59c52574c4ed0f3ef42eb1344bf713f06ba40b392d4928356faa746d54a59659c1c2bf8079c96904ade5227ba9e4d96cc2d2332e964022727a432a8d967499b454dc9ec9d43d35322826f52461d74fba8ce6902a520d11da667d1d9bcd6010998c0ebcf264b92552e2899c51cf28157102cf0468cc4e2833bfb2380d19acaefaa9c4dbea0caba272ba753a5018d38bc92930d8e4ace8a36a59c4ce87bba13cafe1339a663ac5818af1d8b09bb8cc34022728ad2526b171afe517162b4ab13)
    (by decide +kernel)

theorem part_2_0_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1e51ea19f0cb169dd71bd3d6478b50eb450ab9ed0d13aa7486cab49cd8ba9e2b43a9d32e6ad43c50ac49bdb8b2f56b2216d8b161dd4bd8238d5d645d4f16a5a6c6338e5b6b422ce29b1d0eaf50cb8688b4eeb572a88d38aa341771ab06b8a0cea384d135b8c805e05ec0299aecbae283bb1334362708589d36c3e6e5d7533c52aa8e1cb90d7ad3d3274e66c621af8d12a600dc895220716b126a7935ccf6fd6deb2638b52ea19a2e851d18a34e61bb1d1edad5b61fe7a51e281be01860afa11b2edc738b5262eae3f85c9b341b0aab733e0619abec39a2c38b52eb85d66d52dc0d3d029da91bb04)
    (by decide +kernel)

theorem part_2_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x77c0ac1a62b5422130f27ebb9aa442ddaa69452ed630c5275626aebfd1325a344ca237557277a958f4ed49b26511bad04c261ec1222d660455f5651499d4eb392d22262355778ecd5b96d50f16a5d8dce6c9ae25f098261f0f29cc10b96b4b58b1924cea98618a4eac6b6cfdb436e2c2aa6511baccc2eb2b5eb44ca2375aaa572bd453805030df7945066fb74e1a6181ccac5f1b44211325ab3698f8678a5569b972e5c0)
    (by decide +kernel)

theorem part_2_0_85 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 0, 8192, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6c757832c9eab648b336519c25c4aaa49cc0ed0c40c4452fc8d3b4c005c9e92baf4861122f55c2b3c517a5529e95d27c52ac529d192e2555b907536c02b2171b81bb224b485d8948f422ce2ab763ba6b980d159954c261f0f3476ad8a7bde4f3b694d456fdf8d3253f4a958c6634f02f80d28ad24957b7f32d846a8b944aeaf51a2508992d54e3d15e4592d57099d655901e3990d25a0cdf751a34de98d06b8a13f3be6bd428942264b55f50b24c96ab7d3589315aad472e5cb8)
    (by decide +kernel)

end CompactNopert231

end
