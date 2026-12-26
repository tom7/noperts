module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 234 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f779060f0b95922f285d413178799f84b17aaba1990658bd5f2b99f84b17aa3ce6514416d902962f53bd16738d466217b390b17aecad8e1dce8df12aa131d878263b0f1e79bd9a858bd77013be8062f2ab223bdb4c5d36254da2f495d63551e98b3ae4e149c0a58bd419526c2ba927dcf2f05ce587705c317a8b284c761e5629ac1a1184200c969a3fa2c4cfab90c5ea2ca9fce9c5151558e249c720262f0f3e50c2de917195f5be5616cb86e5e05eeb6053460d5cbdce7414a2eabe31821a2e5babf99c6b145e60bbed7329721ddbd780a86a8070356679d92b63841aa7e2b565579ceb14c6d5ac3e772362b2ba971b9b86d2d7b64906aca195a0db389710abd0d9c4131b87aa699f26655f7ccedb9e2f519ee4e32e77ce1ff3bd22d595eff3e884)
    (by decide +kernel)

theorem part_2_2_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x334e5b9195bd0b3699dfebe030bc3ccaf84ad3abe2da2af634b83aad9b3bb742bbf1b9a71696571e8673d14674615b74f5c38e4aa0092ce2e34af8d496719955e16c5ea39ed7e228da6d9b149b4c2060f2dcd3839a5b5b595d3560cb3699def6c637aee9c36493e740ec8e03427159a54e37e71698f145671f76da72abfac3763841ea3b2b565542193906434762bc062c5a77544cd3cd07a1a715bfa8cf4521166d5bf5b46e1e57b90d38aa03ace37bdda0d2b6272bdd87d10)
    (by decide +kernel)

theorem part_2_2_65 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x70821755339e95a8d241caeae738458ad56af8a45e9b1b2e4857e34e2e54f0cf8cf416aae514baadcec9534f01bec95cfec7e4dea744f193d692dada2b71af8021d8eac177288bcd787d5dd7f74898c9eb316d78927e4c7947a385c0734a2b74a5e5bcb6858ad59e78366b058bd6a87104c5e1e7b7e77a65b5f8945ce7944c579db4e6c81a7334a2affdf166dfdc05f718cefab376d12830082ce261cbd936688262f0f35db5b247673a2070c5944ceb7394a43719a712bb0b06663560cb1799dc5860008039ababec69c4ae97db5b9c6587c827d9f78ccc577e2ab46efe51bdd76528a0043986d00225cbfb9fc590db897c4f5293546727acc5d529e8ec3a7259554fd6937db79776155455ca282cacefb53b168d9ace273b9349aba644a2f5aadf397395af996b962f5a5d888f5a45c47c4aab4dbb873621a515d85ce4ff563657f80744c7b734a257fffab01e288689ed2c68c70be0aed9d09ced8d28bddecef373d22b32ab9b7e4fd48bccab51c8)
    (by decide +kernel)

theorem part_2_2_66 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
