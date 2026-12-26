module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 46 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_165 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 20480, 16384, 17408, 15360, 16384, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x102ae705b68f403da1778a4179bd8ad04d34b7595f59d5e20aa8f49cc6f105531540c69f06f2082ec0a74179823c4157d9f8d19ebb3ece7b05ea13a31a3709ddaf6d39c301e20ba4162d11a575fd80b3ea3d396b737878820745925b43d443dc05ef1b89e103a0cceb652f39bfb8af5082efd52b3567ead04f505d0e3205f0edf2357ee5f5ded105d1764e637882a88b655df26a09dea5ad791b8df5c4f6a832daa3edbd13f6e2a17880ed892aa345a81e25487044ac2af37b31e2569d4da211f9f1559c9dc0f509d88a0364118f12a442747b7b1cceb6a27b14e93c889a6c0b59c535388f4ad679041749d971a2acde2081d622)
    (by decide +kernel)

theorem part_0_0_166 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 24576, 16384, 16896, 15360, 15872, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7bd656315fba3da20bb801b5c65888f79e3b84634fa57cbab60b417a862947de675a6826915ebd157dcb1631735e373ade5af105d90a7235b84af6aa98d08d6fc5c7564f1eb81b7b4620cb31a86f1203e678a8309ed0ba44)
    (by decide +kernel)

theorem part_0_0_167 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16896, 15872, 16384, 15360, 15872⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4f5f8abff2b482572123cdc056d7b108f12aa8abbdc540bdaacd512dbab2755691d2ef398c6e734d4bda410658501fc28ba5dcd8ccf6882eb5c3b250799f040bda274e6848ed32a8ea4a17904e883401fcd3c2d2566f165396891e87b4820cb38fb09e40e7e87488322c8400505e413a98)
    (by decide +kernel)

theorem part_0_0_168 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16640, 15872, 16128, 15872, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf3757930bc4af61eb41cc05531e7d3bb5e20bb1d69764de30ab361a2dca05e357ae74a9b8ea1286dd9665027902ec533f89e20aa6460d7e1c142f12a20)
    (by decide +kernel)

theorem part_0_0_169 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 20480, 22528, 16384, 16640, 16128, 16384, 15872, 16128⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1ed0a09a6d4f0423cd5f9b1da2457902ab5dc27167e1a848777b65a77a9e43da4106574bb5f622a67aaeb9b0db19ab4f2082e8508b7dd3e2db5366399295a5c5aaaf631e7729b78f6904195c2c03f355e4e98bab331e7d3bbda410652f5daa59dad0c6a7186baacf69041965c6cfb6689900dbfe6ff53d1d1f9c3e4f9cc43f085e89ed20654e1ec057d6ca324d1c03cce0c0ad4e6564e9ed20832918070291e6afcd8230031b56af2082eafd5a93cf358d2af2082ececc2cf6686ed9d48f185d18d0c1754a4aa76b982f209d3dbbcb9548a279154f54667a895271150bc82748)
    (by decide +kernel)

theorem part_0_0_170 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 19456, 20480, 22528, 16384, 16640, 16128, 16384, 16128, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa82933b9d1d82f22b416b3d2c4a179156686cc5db6ed995e4185decbe33696ddc5696c37902e9756445d9396a3c830ba354d76e97d46e650bc8376694f6de68278556a944179bb593d7b26233a4ed86f205d7d2475fd3a723c830ba3a0cd20bc6abe1e2fa49b79a09e40bb11c5745f92266a7946f205df4d70b75950bc4a91a63bc912ce445b8e9d26823c4176694f4bdc8178956b110bcddb46807e86833f755f70bc82752e6371447882a93655fb37882a87d2606995eaa3c820bb11)
    (by decide +kernel)

end CompactNopert231

end
