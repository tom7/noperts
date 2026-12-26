module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 7 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_15 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1048cd8d231a4d8c491941ccd201680ba047818d269dc831a4d34a62858d578c25feba0301b5c3a3e5cfb20d6f7c1df4a48c2094962a09b2b7a255f45a02aa8043df90d7ca14d0d3442754bdb775b6e50a62c6105ae010e8bd426d426ac05b2c36461e17048c32a8307127186dbb154c185d715e84a5761e9945982f629d760f76b502c52ae567653708b48559ea74c67b35b06175acd4e482f62b4e59d2f02617b56eb98642ec8cbca40bd6976091984c371af414b39e70b6242e881f08d7b7330b16adbba77520b5697535645790fa4a000ea996daafdb4b4d977e4a55cf58b48c209734ea22763348b48c2ea62919abf7c4a8d691aa0400271af22a69c179cbb61b6ce78053fc61ed40b431c9144d59a6928b658b62923083570223fdae9ab058a564606839eb66912b385d509358bdf000be929bdc7c7112004ecafb4b60c2095c4bf429858a564778ee9c8388176d663d41764efb04162d556b2d49c17036f285ec3bb1fac41af54168b81c4ee74ca9989ab56387b7735248168d42c58dd9bad599aa87730b5691ca91)
    (by decide +kernel)

theorem part_0_0_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x451bd6bbbe8dab51dbc006c4b53589ea43b49bb1d2a874ac12de59acc27a90095d31b2c00226eecffbff2a14f101d2665614aa284055e986c8e31aaea4bf64a841761be7baa29526baab01ea13bd8ac6c82014254112c5112ccaec8faa9220bbd8ac8ca2014254cdee69ec8850d5b9056e30282a83bc561a820541fd22064114912a7e462acc4a02ac0c15f4ac38569819e607bb1b1713d4804b862e758c254413d80764f79995852c8a7880e8326fb8f7332b27a508ebb0b1994488cd06282f62932a865a256514c12ae3921f224249a150b549757926c76319b104f625dc64cf8e86313daa75c9d63c51a98aa05ab4bab750ca795944f62d2a46cddd084f6ad0267d9de105ed554)
    (by decide +kernel)

theorem part_0_0_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x34b42531aa2454f913388c12c338a46154bbc57d6a8982291bab1e9f14c2b4abe842146938554f115be4e9daa817b52e0d1f5b0b99398c9ab0a17ad4dcf79c1b6c7926afa9fd5a3179dd7869c63ba42a49c720c93dca1ed35536f40730ebb3aa62f18256998aad6e51c52aa736d8fc3a99206293bafadc576e40bd49cb9f7d92fcda6f29a3097dbda02f50dd123b186e126230bafcca1052354bb449575df8912a1624eeb40261c168cbc940601d1e440230f30f04e5f0b6b12197a095269c2aaad3576adf66205ab4baf5ec76b8e9ad6105971685d1d14a134e1550098705a3)
    (by decide +kernel)

theorem part_0_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1fbd7c195d44c52af8a4bc6a60555dbbd909ed5646be31985ab5551a36ab0f9ebeaed122a98308259d3b0c0ec8c7a468c98656541830ca19e707b54ef585ed684849a50c18b50ed4dc521b5460f43c5aa7594ee9c4753740d61670b7859bbf1720f71af7b926f98e0e82602ad875af8b8c1a918757adf48f06aad4bcad4ae2285ab4c59b40130e0b4)
    (by decide +kernel)

theorem part_0_0_19 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
