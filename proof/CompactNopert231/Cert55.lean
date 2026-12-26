module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 55 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_221 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22464, 22528, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1135fb792a2b3c815626bf6f254567902ab0d74b5518407b89930ed40bc04ec71e4105d52bf1bd0925c2ed31efe33e5e4185d1eb15ca97b8f94b66d534813c81762da8c64c17173ac5612876c648f185d6e2d452843f14fb0eaceb1d4bc830bacd5c535109280e6f54536aacbf323c7904174f7be7015577506367a9d0f20c2ecf2055e8c8ccd2cfcdf44405e413ad15516c9b51e461edb9ba57e9794f20c2ee62e5758ee4c5183cb24c49227902eaad6b36a78b0edbb755fcbd2f20c2ea2132ee2801c99117588d1ea1979041762623a3aa11f770e971a65eb9e54f2082ebcc397acee98c61e52589409e40bbb570ffdd73a8e3c25715813c8177d3001b73f9c44c1a7bce78923c41757fb3ac1cdbe8e67e16850f2082e9f54006dcfd7113069af59e648f105d1c527c91957692249c28b80bc82762c7b16a23b44acc4d1d421e4105d6b180cf9d4db92c1e5f5ca692a482c4f205d2a43f6def1b6d1cbe2eadef5da9e4105dd470f4769b8d78958a713c817549fd2f61a9a32f574dfabc979041757f6ab0c5b0e19b1a89de4105d68857ba715684d9e3a2cf2082ec5975ad2456895987a5a8c3c820bad1)
    (by decide +kernel)

theorem part_0_0_222 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16384, 16392, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d472905e2572b5d23af9dde5de2e1e6646222ac4f205d64cda63c6d3b6bb99c779041754)
    (by decide +kernel)

theorem part_0_0_223 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x133dca00e5902e62692a30f2082ef164e49092b848c37d59cb1247882e8)
    (by decide +kernel)

theorem part_0_0_224 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x806c9c3bda982f22b88bb3c6bc32ac54f4c7d0f489e40babdcda75644eb2df9478b40b057406c79041757a080036c30de9654634fde1ced589e40ba5b22b52a68b7c92332c35535f9110c6ad7904176f6ce8dcd1beab32581f4e2b2e2ec2f209df16001a2bd393bcf4c8cd4077447882e919674f61df2f8ba218a0080bc8277aa0a9bc64730a55167254290bc82755faba49a9a61aeab3c820baf862970b3717444ab9d53017904e94a3ff5f476d2302f3755c8790417481b50b84806636de3ea7372298682f209d8b77145a567311a19377557290bc8275e59d3d877cbe2ef391c4604f205df44001b630ed2b515a7de39dd427902ee5c5a3a0d95ad34b8d4ec9b227902eb17765213cbab1e7533bc820bac28cff37d0743472febbb75d70a7904174fa68000db461e691ea1e7f3710260302f209d3d71f49d898293a25bc8180bc82766ff1d4f61a1e049fc931c826ca0bc8275a3599e3e007af1c61c2e26e867e82f209d61dd27a893fe7114c169dbc89dcb7904177d2001b63fdc44c1a7bca77923c417592cb694451c9505aeb7e6e979041741f58b254bec6ca4fedc3cc05e413b3422d1ef6c6d99ad497455690bc8275ad29c9f51da9a63478e4e89a44f205deb4155bca26724a09ae5bf9b9447882eac9ea3688afb643c6c5f3dd38a7904174ac7b16a23b44acc4d1d421e4105d688)
    (by decide +kernel)

theorem part_0_0_225 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16388, 16392, 16380, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x40364e1ded4c17915)
    (by decide +kernel)

end CompactNopert231

end
