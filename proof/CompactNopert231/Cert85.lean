module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 85 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_393 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23040, 23168, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100b0f878f7305e45626df6f64c567902ae9909105b589d2eb9cc7206f205dc01428658fa55dd649d077a42f20ddc5d3587187a7dda619cb76e42f20dd054b05d985ce3dce8e45de4185d8b30d17592ea3dbe7e15c6f205d7d799b15a937838ae4d2d2548de40ba226df6f64c567902a927fb9b130faab131ab23e59d285bc830bb9872d8b76af0eb3d1ee37902ec598dae60e6438a11188f185d697e22dca28cd376df5692ccbc830ba0e98c4d656dd9dec57447202f20dd8bd6325daeb473d51b6a5b017906eb)
    (by decide +kernel)

theorem part_0_0_394 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 23040, 23168, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb080be746d3a70bdaaaee765dcd8ecf205580649c3c1a982f22a6473cd39e6c5b54d6dc537cbc830bb9701c2d8c628e17b55c624e1cbfab3b58ee777405e41ba0fac4bc5c94e3ae0a7ad5b87217906e8cb80e16c631470bdaae2e95c36c0d50ed316e6bb7217906e8f564f22e2726a6e11c4d4493f4478c2e83d716b3970e39138aa529823c61762eb8b974b5d44e5874a7440de40bae0161f0f1ee60bc8ab2f25488b44bc2e6a3c8e1e4185deba2f78a95226c071d726a53925b23c6177ae7faa312ff253eb08d1017906ec45cbae3352fcba59db43c073fa9e4185d1d74615152a157cae28a2ed76e39617906ea0fb310339ecf1d167906175983a4cd2eae59ed1c0d021e4185d07d4418d174dcd5dbe4dc2f20dd8b2e4b433371341743ef15017906eb270746eba8cdacaed8daf354bc830ba5bf9ba914d09bb43074187906174c4fe37ef3ded0d59e06c116c5702cd36a15dee75f8f69061958)
    (by decide +kernel)

theorem part_0_0_395 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23168, 23232, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a875ac0a05ed572e0385b18c51c2f6ab8885e6e22179a6eb8335e438cb9b1b69b3932e9e4185d441cf76ed4bf6976f6700ab9957b7906174f419a4178d568d1784d6b110bcdf5208c45cc6c546d7470bc83753f6a2798b05f5de33c830bafa0cd20bc6ab520273fc57f007d475f1375152e0dbae546b6f1b17130af9ed20c32c02019270f06a60bc8ac6d7f1ec888cf2055243f39961795d2ccd9de19a134f20c2e96dda33c68afad0b4b7c4f52f20c2e9d4b6d97637689148f185d8b49350c314a6941eb0de40bacb59d9c66d9839778cf4689dfee7dd8f20c2ef81a0a373376cca478c2eb1e816c287b2eeb2e124e17906ec5eb0f2bd61b29e29db92a80bc83758)
    (by decide +kernel)

end CompactNopert231

end
