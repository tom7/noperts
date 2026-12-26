module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 8 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1fbd7c195d44c52af8a4bc6a605559c2e935e15647b7299858b5551a36ab0f9ebeaed122a98308259d3b0c0ec8c7a468c98656541830ca19e707b54ef585ed684849a50c18b50ed4dc521b5460f43c5aa7594ee9c4753740d61670b7859bbf1720f71af7b926f98e0e82602ad875af8b8c1a918757adf48f06aad4bcad4ae2285ab4c59b40130e0b4)
    (by decide +kernel)

theorem part_0_0_19 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_0_0_20 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18660f7aa4b9e357cd2177a50c2a352aa57d0562235180758f173efa1cde975e2d12eec8a854856fe20f8e681aa4c083326ac2edbca17a46ea6bbbadeeb6ebea19a46e893db5d4106b42a591093337fd739d549a42ab21834ccd4434547a7991744c2a9bccd336c89182a42a8421ca4eea88e82df3675aca26a0ba18f4531041cd0ac111b0c5028568541e442a362d99d2cc2c8403efdf2ae3dc002925f00fb77f13a69cc13d0c54d68186d704b64f64b8d40cd687513a4b31adce8712e31d9bd47dcf31e248da4cd430cb209fd0e228250aa26b1ba5f22151b20d7bb6872be8b9a02ea2242500a2caeaeeed30e998c2ea9cd741b53294ff569d9d26c2730e1d54f844d69186d2c32d40526daa66355361d49874a91d54cc617404c92334ba251f38a56dab942a489d984ab206c71fa9bb215a55441ee92d5ace74aa86103a9b4e1aedaa918550de49e2ba5d2d0db0b8badc2de5ca362d4908356ecc2cee57566817a40ec3ef83cd004d4e3ba6e64f4c3321854a9ec106573317b20ad2abd4bc7bd4ab855b313d2d4c2af363c3860c5a476b5ca738f350627b12eda601e76c68c17b15110c751cd96d88193d2eb6a3c4918552b318c538e618ad2eb946736a417ad2d829a2)
    (by decide +kernel)

theorem part_0_0_21 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x12abe30c23d215622586dc81a96c54bc6175c76b6bae8f40556dea7c076aaf40d53d262850d5b9951f9116cdc140f48dd2fc72b20a92aa69989062f6f0a9543101df807ba30a80aa766aef14574f413d4877c8ca014d1cb6857a84075cf187492a0aab3774213d0ae6d3c4c789573377420ad2aac3132abe147209ec43800db60eee8c2f4a802d94)
    (by decide +kernel)

end CompactNopert231

end
