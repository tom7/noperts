module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 207 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_213 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf44e11e2d557545631a0cd169dd8b9b993c3e2d43c5a1749543678ca9c8b8b4ce9b5eff33ba94d9bc9f39fb45ab3165711c5fac9c5a755ba612a640018ac7ea0add20047b8dafbdaf4f34c14b8b4e30da956eeca4133b0554baad8acc2946b93fcf82f620aea82799d56c56728ad710)
    (by decide +kernel)

theorem part_2_0_214 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_215 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130987919c3b546f566256c4e6764bb80d85409efa353a2dda2b49852a6c74ec719aa2b0bad3181434ddec8b8a68b4eea710a3e34a39131389d14ffb2adea8205ab53ad0549bc8b172a65ce3b2d6a59b95c9dc49e50aae3b6f284eb1259032725d2edc7b4a3e03ac812272557ad6d1cf834b84175cba8c41725569abf118c2e32b1d18bcac0d4e8a95ea0bb459aca2d6a17a9551a66448a977d506d432715af66cf090d89a30b98ba90b00cc2ba014aa62ca22f728a1b59ecf01dd2d11a798b56d23264e10657a211492abb968c42725532192b88b9a59a350b92275a7d52264da14c0aaf2eadc062a2bb3598c81d4a18a954d0813078787f2066bde375f71c614f171832a3c3ccc8007be6938002816af9738d17357a7a499f278a62b6d13e9b5c5ed3943aa0f649c33c5a9761f23c1038a57f996409f35e3794a99b159ca1b501dc508d15aa56c9fb1931cc4015da80d44c92bba6f6c2ce8c967131036c832a3cc9581a00814e75060c5eb2cace57389aae145c4a175bd448e0f15f360a18bd4ea6a16048553a3b97bab1b568bd692cad1e314f55399a2e2ba5a56c33b203e848d8d3885ae9e347659e809f89d16e1d80a06c7c70c5eb34a5d28e51bc8e02421242be26c9c317ad52a738a3adc638bd6575a11a)
    (by decide +kernel)

theorem part_2_0_216 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x45e1e0d9bf9781ebc70bdaaf6f599004661e6c68f355c88330840bd891ca89be1a417b557ba4ccb6f67a35230ba51cdff31a56157b1b3607c020c7e13c2ac03352c0385ab50e57a5d8274838d69e3cec7bd457535630ca5374a3b9e42368769bbdf513d891cedcd84cc420bdaaa4df76162b6cc6dcae450bda91cac774e1732aa18556c8)
    (by decide +kernel)

end CompactNopert231

end
