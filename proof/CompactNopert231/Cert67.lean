module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 67 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_284 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22528, 22656, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x61b6b20673da60a0cf20c2ee98a1c46a9366e8ba73dc7b2478c2ea1e6b290ab3333e1d0bbc830baaedb73cc5bb7b1319e4185d05076dc4cd86919b1e8dde4185d8aff78cad8bf162bc830bad2bf570a2eaac35d5679061774c149e2354e9b19d0dd2a7c23d2c8f185d4f5eda65c5bb51ad729c43c830ba4e7470456d661aeab3c830bb349a3aa1b4b71565311e30bad1)
    (by decide +kernel)

theorem part_0_0_285 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22528, 22592, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe7743721303509d9eaee92fd1796f20c2ebb931c630cc35903cd234452f20c2e9adde4c1441a73618c5b3f53aa790617550edddb50f51895b79ba6be25dade4185d297f07b4e30ab99a9b5ab8937a9e4185dc03ab6af194c51eb1e87c09e40bb8c58c3da33c763b6691a81bc81751073e4b7caabba8317414f879061767acf3116a5e678625aa1e02f20dd6a26a125c2e198c79c8e230478c2ea3f31b4cf528c2c99a1cd2cbdc4f371e4185d552b606d33c661e6dd6e8afc978b7906174e6114cc5cb8e42e8a148608f185d8bddc568168c23b3b134487906175a26f3b6ac0e1d09b6c2ec55a054ef6f20c2eabf574a2eaac35d56790617583d5aa83e598a8d24ad92e979061756de4ac631183b00fbb69099790617429e53c9331ecb353679041762bfde32b62fc58af20c2eb44147f3589aa59adf2d93bc830bb3af43a216c6d89a8dd5d92490bc8375a)
    (by decide +kernel)

theorem part_0_0_286 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22592, 22656, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3a327f11f482b4273220f04958454f1e4185d725324b178af65db338cc3c830ba9331635032ebb9aab5cb7f3729e4185de2c8ae2926d69ae45cad2391f4478c2e9f565299b2846d943d50d105454478c2e832ef6e285ca961d4a9779061762ee564db1a2cf1d167906175a8aa102ae99fc7e2511db405e41bae69c98b17b3b9b199e4185d2dba45e01e4a97c6075aaaa5e4185d476ebac68d2a5b22cae49484bc830ba563eb6d33558bb34f4b50f89790617422ea391db2503460d03bc830bb18eaaa819cf6b7a7b3c830bad1734e4c68bd9dcd8ccf20c2ee00512e4dc853392ecbdd7492a0bc8375738ac0f196bd0ac50dde4185d0973ba40ce7b5bd3d9e4185d9e828e63aaab5bd3d86f205d6a1d6ce9e64e25ee3619c6f205d47363ed9f252b59a3445a5f7af9e463c830ba8833ee6e275caa61d4a9779061767419a4178d55eee2b47664501a3809fc3c830bb1a)
    (by decide +kernel)

theorem part_0_0_287 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22528, 22656, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18885e6be81715b9a85e4570da6c4ad048019ffd7fedd9f99fa3326d89e2488a1e37937e266d13da4186dc0194b4c174d39c94b92c11e30ba16f5b45d7d463a2a33c830ba1c)
    (by decide +kernel)

theorem part_0_0_288 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22656, 22784, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d472905e257c6a5f976a58031ffa7fd9be5acda585747a7de8f8346f69032c028ffb3fdebcb6def5a71d9ec8a5014d125ffd3f06bda418655e1b9eb72d074fd11a45f59ef4f20c2e84bdd5524e4c488286b8b9879061744)
    (by decide +kernel)

end CompactNopert231

end
