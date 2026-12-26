module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 270 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe55aae615a55fdbea346071647df3682d1daa63c5ab14b5cadc0f6cbc53bf5f75755370d3078b52294d3a7039aa1d658377539eb1e2d48659a73c09addb74287dcd176c783521962b66708f16abe5b699323c5aad5a903aa482f253e63c5827626f971bdf34a46db5094e37d39b6f35703ce02f6ad49b676b285b11e5885e1bd5b89a9d3159c32efd2bf7a45db52ae6b65db1e2d60a56675882b4aaea700af30becd5b6c0a951c409559313629762c49cc5cba98203b2db92efa53fbad990e29004a92203a5c69c8)
    (by decide +kernel)

theorem part_2_3_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c5e1e098bc3c131787811714d88b854b1f57242b36df38fb34424e4982f3c9bba37231a0cb1735d72448815eabf9e77427db0d8b37243295454301494b13a0ab00d2d76eccb6bce18b9a62dcdd46e5667d27138b4c17662960ae125456f1b32ab2a276488e8ca62e286532cf5596690560a400d48a52003a98e6c0e8b28b432f1dd66aa3deca74d85677730249077058db92796c0a2d5a836f2c2dd6b428f831ba4145a6767d084c96af5ae0fb362513a69be7c9ba5b6e65145a6762b8b680cf5680737c814c6a257345a714ae2b66708b272bca6b66708d16abe5a3098ec3d3d3b00e4910688f6cea9c6d2e98ac419d999cdfc7992e215de2f984c761ead61d6550516aeeaa72cbbab3cf6350ef98cf22eca9533c94aa461065a15a9e1a67e48cc4d47af60c5c934ad3297b2a34a154db218418a5576c32136225634ad79ddb223d6868b44ec89e4dbb92290aae6af1f0c516ab1d9549d06f575981e4ca86c4e2747c5342d89c4eb6c5e1743f2c03a680e3db68ad2714b225451050e42e4103383caa8b4e19d818d9e5062aca83eda7d48aa8b4e19f874e0dc8)
    (by decide +kernel)

theorem part_2_3_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x131787b7d1e551dd42e32cfcd95e6a3d90d5520abfa463db0a9a62699660bbba10f0c4e32be97174aa2ba5518e3b52cd5984edb85cdaf5289a654c8826370f3350f9e6828a96e1be7d99095212dd57712e24ae9148958906774ca2b52be37cdaec78d8c6a8ac2efd5f3f9f2484d4aae984ca2d5ead7f2933524cd5a4e2971c2079993059e6de5dd99e53b569106d8d9c14c1781d9dd55c52175b99970d315aa62669c19651311adfd67352b1efb086d15a557284)
    (by decide +kernel)

theorem part_2_3_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
