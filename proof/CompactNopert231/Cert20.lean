module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 20 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x113e6b544542f4aa5e9b124615529d5b143b985ed53b4b305101b053728da90b9094651c04c382d1e5dbfde44ac2add08862954c2215192a691ee714ac4f5d00cceaf16ad4eb70130e0b469c7a924615604cb50bcc9da347758b91f6a8718551e01b6e653485d513989330aa6aa95c699855466f9630cd2a84db989330aa707f06609a95008e9910246ae00acd7607a08c5c958d4125a9d40fd334618d21567320202a8048d573504cab546a40c2ec09cdc94302ae08c0e90ed46db50bd23725d8d02300830a02b77dd92f605d810cef59835ac854c17a86e43518a098905a4455e291815ce42c82d5ab231fd5851cc1050dd0828cf350c0a47df51a3a3c051d0e8aa60c2e0b99d208166951370130e0b48af8375561d26943149dc1c3ea1159a626a0160f0e1159dd9764c62b49dd69c04c382d1a)
    (by decide +kernel)

theorem part_0_0_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263749eb41358ab7212417b5527005ed55d1c3a384bed906d489d8c1357219a720da90ba52d51bb06edadf59a0ded28a58e810bdaab2ef168c2aa8e02610168edebfda91a0f48d182f62dd0b510ad2a9a99ad7d9737f21a7a528f9da4d82a094b4e30cab89899ab40b56ac7013080b4682ee52db92298b98d8a99b4619627db7f10de90baf4b6bed741b42afa4cca92b985a91ba426141691971e2936ddc3054cc61767616c4d0fdf9de8a59d25185dada0022450a727eec148c4eae29312e502a1aae662d5c2c9348556e370de4998c2eb3156d97ed548c2ac847e79cc907275a99a71bd207760d0e4c0a1aadacae1aa31dbc20da923badc22f712cade76586d485d9e5f50b8649da0ef5c8b97d671bda80ca9ece872688178d5c61c7932930bda36815b4e2875f80cb58c25f65735ece75c0b871b58a106d7ac4cdcc425991285aa1ba5d2d892fe996a36a17a06ecaba864556b7d7c8ada9b33abbd4ceb89ec48c16c3097a3ef1763ca27a42e8a3b5f061b3156d44c50dd6d04c282d227013080b41b36ed611230ab4ee08cbf66d49c2ec7ed33d8aa354460764f36dc34722825242ed509ae42fc0b6aa148c4e87f61183678711f4886763a1d8851d86ba4573245152461b54809400a03b202a7da5330b4bc864f2e31aeeef0570db95edf828b5470dac666e4bb4a26a9540b0a0b489c04c202d1a)
    (by decide +kernel)

theorem part_0_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8376b276c7d2614f16adda1159a60da16ce0b3ab2c63159d56a0375a6017dca29eddca1a96202161ddb15a4e1b60f99c989b15a0826a94f16a432881582d382ceac7bc3399e2b55a013180b4)
    (by decide +kernel)

theorem part_0_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
