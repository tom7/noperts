module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 241 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_87 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x485e315619042b4c1743bb320b4aac699389abbb44e2233cea16730c73aa2628658de12c52ad4b5403f1cce2c485d36585061ae403965152436c6cfcf10d88616a8cea55c5748816996063e4693680897fb4ae0db164d4bb207c892b0faa4521561e53732735e2aaaddb09b98d1e4802508418894c5a518ad6576fd2dd1ee6a152b5217630ce58431e98068542ca29762573b2a7153112c097c6aad2803d23bb586be6013696bce13268c52cf1ef3813160b270262c164ef6d2f03aeeceb6e7836ec4fae58b9a195bc5ea5fa96260aaccb59b6656e48acc17553e74b87014fe95b05ed33b0e70ff21c8a285533daf9b902a32b1938db0679360b4ab8fb19c8e1767425a0958a4c57e62f8f446f803c54c65626149497c088cd2b8af65ff640b9457446d8799df4615cf2ae35c652f9d3944e58e44ec17b8cf8fb9c131c0b38a04c702c88)
    (by decide +kernel)

theorem part_2_2_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c1dadad2b9a74b15b7b101d2254639db1598a1b5f1a660c2a32b46a47a33dec753c99cb305d2d569bf2cce18816a4ceb3d533b8c1a6220bb1d72cd47b634185a93bb14d9b0da572aba672d8cd6470b56675778d1e640b4ca9e4893e16ab902d399e04ba367f090e583345a5786db22f71fd74da60aacfe8e74f0668b44ec9b6718dbb4d1dc4dae2c5ddcb1719d851ac996268b95916d104c582cbfd5780546982ac439cc02d984f78ee2608d8a8c198488c63bb4c3c05cc5b49c831395ee33a95cd9a4f15146c545755e62bd98942d2ab52f0586a30552b23953de98a26220be3d7c593daa616997996c5c749c3c87238c55c40f936972cdbdb55da868708c797e7744c514e2be746ccad47dd9e677451557c5c62ce00f591098d0593bc2dc412bc354e37d339a2e0be3ecbc60)
    (by decide +kernel)

theorem part_2_2_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x108ae727e19046acc5745936ae9754ad32b0020a79fa01daceadc9cae599d4ba29d142b9e2ec8c95ca4fab9a731436bd5a6f87030e2d69ac3a2defa0fcd1c9008745a6286d514e3b7155c6a859bdceca719146b782db990e9bb45c62bb1e674691c39f50b172b00da275fe07132bdca8c0a4f422ce2f74e9f9f579f5e29681d1cb3719d8987dc27c4aabcec466c6566f92757c77188175c6715edff548d8b8cea81360eddac659c8cf899f1a3542ccf156d0e19d30cb38ab110f594d54bbaab02b9650ba31c19b9e2ed40b56574c8522e43237de8a18bd6eb44ebb908b685533051bab2ec340c56675eb57071e4e2a305d6ea6e3cfcdc2702ae2d0bad984ca5b474933c6591bd32e63d067b5619617112ca531e69a817b8ae9d6419168b9338f471466fd7077c05ee6965919b344edc68dcd964fb9d86c976bef6ee6aca194b5dea9d142233b1175c2e695d0c47a915ab5537dd75475d9e17b09142f6acd295ec7ca0817ad50e18a2c57b50b17aa84)
    (by decide +kernel)

theorem part_2_2_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
