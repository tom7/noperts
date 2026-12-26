module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 86 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_390 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23040, 23168, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100b0f878f7305e45626df6f64c567902ae9909105b589d2eb9cc7206f205dc01428658fa55dd649d077a42f20ddc5d3587187a7dda619cb76e42f20dd054b05d985ce3dce8e45de4185d8b30d17592ea3dbe7e15c6f205d7d799b15a937838ae4d2d2548de40ba226df6f64c567902a927fb9b130faab131ab23e59d285bc830bb9872d8b76af0eb3d1ee37902ec598dae60e6438a11188f185d697e22dca28cd376df5692ccbc830ba0e98c4d656dd9dec57447202f20dd8bd6325daeb473d51b6a5b017906eb)
    (by decide +kernel)

theorem part_0_0_391 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 23040, 23168, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xdacef8472d699cb90bdcaaee765dcd8ecf205580649c3c1a982f22bee4f0dc2c6dee17b9529de499c1a05f0cf9a35fb9f54f20c2e8f58978b929c75c14f5ab70e42f20dd19701c2d8c628e17b55c5d2b86d81aa1da62dcd76e42f20dd1eac9e45c4e4d4dc2389a8927e88f185d07ae2d672e1c7227154a530478c2ec5d7172e96ba89cb0e94e881bc8175c02c3e1e3dcc1791565e4a911689785cd4791c3c830ba8d65edd24cd0b7adfd632bcbc830bb4e5028c6e916eb3d1ee478c2eb45cbae3352fcba59db43c073fa9e4185d1d74615152a157cae28a2ed76e39617906ea0fb310339ecf1d167906175983a4cd2eae59ed1c0d021e4185d07d4418d174dcd5dbe4dc2f20dd8b2e4b433371341743ef15017906eb270746eba8cdacaed8daf354bc830ba5bf9ba914d09bb43074187906174c4fe37ef3ded0d59e06c116c5702cd36a15dee75f8f69061958)
    (by decide +kernel)

theorem part_0_0_392 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23168, 23296, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x350eb58140bdaaed33bf08f2eb4b72b417b9588157d66ab982f6ab8049f50636a8e02ed3617b9597ba5b6c8cc52e1ed0abd793314ab8dcb92e5d2123c91e30bb18e0ac6d409584b1f10cee6f8c1ad06d257cd3d76f20c2e9a630032751dd5090c478c2eb416f2e7678d5e40aa6eb8335e438cb9b1b69b3932e9e4185d441cf76ed4bf6976f6700ab9957b7906174f10eb530b9c7b952c9391e30bb16234b995d90d1dc860bc83759f2a1559ea02d90e61c1d55951437902ec9d382582b9c56a778a70bc8375a02019270f06a60bc8ac0324e1e0d4c179152f6f5a9a827e1640b55dae56f89b763c830ba4ffaace9aec0340d25f73e4bc830ba50ec749dab77156533c830bb1646b0cdf232ec6a17906eb80649c3c1a982f22a58bbc33e354c01a234cbd73ca9e4185d5e801e50da5b6b53588f185d6236bf8f644467902a921f9ccb0bcae9666cef0cd09a7906174b6ed19e3457d685a5be27a97906174ea5b6cbb1bb448a478c2ec5e2169ca8dd28cd590ae478c2eb2d676719b660e5de33d1a277fb9f763c830bbe06828dccddb3291e30bac1f40b6641d97370ab9571bc8176257e1a5516d9658aa69779061758)
    (by decide +kernel)

theorem part_0_0_393 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23040, 23296, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x40cba9ec888cf2055)
    (by decide +kernel)

end CompactNopert231

end
