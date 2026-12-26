module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 256 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨0, 16384, 0, 16384, 16384, 32768, 16384, 32768, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26330f63a2d9c529993db43abc5692beef35b7a45ce93b76ac32349482bb62556dde00aebacd6120c6a78fade9329a92195a72e026370f637c592952866a5f96eb3ec4e4a90554e538712939d5ae6918819ad2fb8919cdaae93e6d1b10337a5d729c04c7e1eda3d49338affb7dfcb8ac659a95d5667c30a8aabe7e1c6fbcb0bd53da8cac57909d45a0f366a8de264e2867e0b6ed1cc52a59c66b32f4549217fe5b34e317751954fe08993c2fb4519b9711a72e026330f04c6e1e71e867b189c62b46d9e1989e6641d9595f277e53289cc2bdb88cce53866a5f3c10714add14670e204c7e1e098fc3d455a5a4448affb6d83e66f104f1cc12d8a4a29f8177a3c995b5e3d62fa330a2d3bb1c54a4cdcbf76af7ba64c4e175abedbf3a90f14afdf469abf7633c5aab8b34316c964071f5f37962d51c33f309cdcb870f2efd6c4ace2ea8de90bef5c67ca1f2c4cf8a06293bae25dc9ddac918295a9c5c2d525d6a3acd764dd4f662c05244ea72e5a72e234e5c4)
    (by decide +kernel)

theorem part_2_3_5 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨0, 16384, 16384, 32768, 0, 16384, 0, 16384, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3bcee3af2cfb87c954b4a866d48e5d5660730cdaabd7453e3393db87a4da918658f5afc268c2b893645c3e6d9c417255a9a732559aa96d7d5854cdc30cafdd84b272b3b8edd6342ad993a44ae9c92595d955e125ce699e6a2a6319f5dca49433cf8d68e3a3ba465d185a91bf0f7c8263c165f3a86dbdaad42cd237e58fbb73e553efe4bd8b235498d3c7d48aa533938b3c8cddd37a4cf724a295e0ae91b82e23bbad5f2f375cc5dcdea4c8373a15b41a097a8730a4106d276335652bfd4a4e83e9dc7285d708b876cb7197e57698d44e495f95a3382e23098c059170ef5d65bec82d509d7e732c84d52f0d73c12b23aa8b9b1e2b3b85aa13f17e73d5bcc535b42ac2d176372a77ade554ac417c5deb2098e0593b57f0147957efa7a66ac417e4cab1098e05932e1c56ae6ca7142b52ad0ebe1732a768556e1a11c685c3addf51b5217c1b4e45c4761f81cca8cef6d5aa309d70131c0b22e1ddc3e1a65894ed0af217c4b88c26301645c4)
    (by decide +kernel)

end CompactNopert231

end
