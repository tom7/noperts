module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 59 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_243 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xb0678ec627a78f38777bf8b1857b13c8177117678d786558a9e98fa1e913c81757b9b4eac89d65bf28f168160ae80d8f2082eaf410006d861bd2ca8c69fbc39dab13c8174b6456a54d16f92466586aa6bf22218d5af2082eded9d1b9a37d5664b03e9c565c5d85e413be2c003457a72779e9919a80ee88f105d232ce9ec3be5f174431401017904ef54153788b392a135f6ecdb247882efac633265e4a90d9b54d204f205d8947febe8eda4605e6eab90f2082e90183adaa9b1ae6769dee7b0f2082ecf10b7a64cda6406f4470bc8275acb3a7b0ef97c5de72388c09e40bbe880036c61da56a2b4fbc73ba84f205dcb8b4741b2b5a6971a9d93644f205d62eeca42797563cea6779041758519fe6fa0e868e5fd776ebae14f2082e9f4d0001b68c3cd23d43cfe6e204c0605e413a547e4278241981ed91cba95979041766ff1d4f61a1e049fc931c826ca0bc8275a3599e3e007af1c61c2e26e867e82f209d61dd27a893fe7114c169dbc89dcb7904177d2001b63fdc44c1a7bca77923c417592cb694451c9505aeb7e6e979041741eb8fa4ec4c149d12de40c05e413b3422d1ef6c6d99ad497455690bc8275ad29c9f51da9a63478e4e89a44f205deb4155bca26724a09ae5bf9b9447882eac9ea3688afb643c6c5f3dd38a7904174ac7b16a23b44acc4d1d421e4105d688)
    (by decide +kernel)

theorem part_0_0_244 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22464, 22496, 16388, 16392, 16380, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x33f9bdd5090cf2055)
    (by decide +kernel)

theorem part_0_0_245 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e355a1f01a7ed171bb8fb1bcab865aede4105d54f8bb12600660d7ab779041744)
    (by decide +kernel)

theorem part_0_0_246 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x76260b1463e679c79773c994869b7b44176177016c46a04ab2cc85470de34020adb2c9cc6a79041743398950e7eb5e62b7360cbf2f2082e91800913206e2b503276b1ee6c9cb617904e85b19ca589d26c86d9abdce9c94f2082e8)
    (by decide +kernel)

theorem part_0_0_247 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22496, 22512, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xcaee97b03bb97b175e7489889427902ec6347628dd64e68e30b61de9ba0bc8377650755c6d3c9d25609bc6b8e5b2c8f105d616a6a6756e1f9a77b9ec3c820bad5867878bd643682d0f7e2cc2ca23c4177a98556f0c8b2fd2b45ae4d42505e413a844d7ede4a8acf20555f369ac8eb6fd1e68306a065e4105dea82a6f116725426bedd9b648f105d29aedd0070c816b134951879041762bc4964dd857c9ea71e9b93248f105d6aafa77312ed61b6c1eab544bc820bac5dd9484f2eac79d4cef2082eb0533dca00e5902e62692a30f2082ecf10b7a64cda66bb99c713c8175a)
    (by decide +kernel)

end CompactNopert231

end
