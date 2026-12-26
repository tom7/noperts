module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 262 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x71df02b348109bda70b27ab8f5d82e524a2b59e073976e6e29a0ad3b998526a4d2c098b05936bf1cbc418a490baf4ca10e495a02e4131a0b20b3f16e2b7e873e2f33d524ca64b33ad657e663158492d2674afae2519a4954be58cb1a6235632f93d3a843925557c5d9f78999321ad0b4bc84)
    (by decide +kernel)

theorem part_2_3_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbd3f2b8397340c94566558c9de2f376eeaed69830e99382ccf86f309830597370c621a2f1a8aa05ee496509850596151b4c4c054bdab45389c92b50ea7409074135234a2544cc651134e61bb3e14d0e88cb6cf174c5481a4928c52b8d0d41b4a35509ff12accb204d43914b62e95e1f62cda9106a000ad75ce27084e695d098405946b0b4a692a40cdaf4761b31aa083934ad0a9f46e7a865367949b12cf3d54a460041d6fd5f935bbf439459b9a90d63f31fc97b1aae6ccb03ab64913b9cc0ab82b6b44b8a37504c302ca6d0364d99530131b42f41b4a34c0ae8dcb809f8fd37c4cb03aa65113b7b4cc2eea6968c4ec3965399a28da955aad91a334c468c6f1962154c3c760122d49d986bbe645313a332d9355d887af9a706c7b69836e6c6b775a74ca2730adba15a25fb51b52adb1d04988d572d7f38e438a5298a32da37c8f14a535745cc45149d295be4c4613080b2)
    (by decide +kernel)

theorem part_2_3_26 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xaf2698aa0ff3b028a93ca1942614164915e113acad2855fdd479290ae0a53ad8c75cc9eb74b940fd881802d9519380c9ca2c9194667677af8d5617c5452699c86ba9d281aae364e5f8b09cd2ba60fc748333344a818282cbf9d0e4c4d3abd2a4f46969d571474a60da612a77cdacb320d469cc277ba74d6f43b52ac6ee6b5ad5606550e98f16a5d8253c5dc1b89a5ee0b53ad826141657bc36a82dc742cdc16a6f8cea9decd681b7d96e4794ae68832db3b8a222b9a27504c282ca379e44e48928d6d453096bc0eceeab6251352c468e28a0b687206bb50cdc9771fef930337081734aecb5a17640b2da066d2bb4a436a835e342cda17209b06b9d5b19c6db9ca863b7256398fb0d918a296eb9c8f10a2d4baed9e430e4d4a92e7df4e228a549ab9a813120b2d585e434b44a431f5b641caf4807b8a28b4ce4b69d1865c262777c805e7bc3787d72747b6a76c8e618adc6c380ba61806d571e35711c74c5a314ae799fd2694756051c5a776338b12c8fdacc0cbb02f12ea9945a71d520e72de9ebc51b032262313bf3a2988d280b9353e584175411ba92edcca70f59b364939856ff14a9824c4e275fceb9976774524d49dc84beb76a0444d996c560c28a46e4c319ab5a1859e31a21e2d4bb1e9a09a682a3ea51ca2972148cbfe3961d2ccf16a5dac2293a90264c46130e0b2)
    (by decide +kernel)

theorem part_2_3_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
