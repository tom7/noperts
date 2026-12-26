module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 53 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_211 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22272, 22400, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x73cafd18da45701cc8f3558f2ee21458108583d56a897904176fc1d8f25c5613c8aa63309da8bca71cca7c73146e45d11e20ba3424c8f3569dcd2b280e318a823f633e74a9ad8f2082ebec209168c09e3f6d3870bc82741)
    (by decide +kernel)

theorem part_0_0_212 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22272, 22400, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x79c9224aa6b12deb1e87c3c820bb7075669e724893d63b0e813c81755af1adf215a93597dd96b097904177d62d92b1f1d3c3b360d3017904ecc1b9b64f19545532ce14c05e413bca051b88472e614eb63b5934e88f105d4a7dda0cbc02fdd5d9e4105d854c3eb6f1c5dda10b9d6ff89ac1ede4105d198343e5bb6097b8e9d26813c8175ab8dd0cc5e592a247aa3c87a44f205d679e1568348d272fa9b9b0f6c09a9e3c820bac16b1549a6de230cc63745cbc820bab9c76236c41cc79d4cef2082ec3a62e3e5b7669927dd0ab80bc8275a37073e51e725892a1ac4b80bc8277bc8556fecb321d1d6a576a74d09e40bbea352ec78932d96d36e27902ec5edeae276a3263cfa777904175ab972ca7993897a9088713c81773d96874cdb2cacc770755253d09e40ba88d30dd90541725317229892e48f105d8c7ce534d4db3eb3f0b4187904175ad05b1e79d99ae3477a5b8b644f205daee8001040e949f147a702f22ac6d9c74d0748e0a954d018314096f2082eed28f9b5b9adec4c613c8175aab0b46769b8d70bc8aebb258e7db05b59ae9bdd32d0a0bc8277b061f1a6fe7d01c125c2f209d68eba258e7db05b59aeddabc4b9a13c817555ecba0899e5a5a742cf0f2082e91d066905e355e611d843f37d5664b0393529c92d89e40bb11)
    (by decide +kernel)

end CompactNopert231

end
