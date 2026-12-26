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
    0xe55aae615a55fdbea346071647df3682d1daa63c5ab14b5cadc0f6cbc53bf5f75755370d3078b52294d3a7039aa1d658377539eb1e2d48659a73c09addb74287dcd176c783521962b66708f16abe5af78694d8be2878b52eeb30f9dce4d2f7821e2d502569be5c6f7cd291b6d42538df4e6dbcd5c0f380bdab526d9daca16c479621786f56e26a74c5670cb4a83aec81580776583161dd6675882b4aaea700af30becd5b6c0a951c409559313629762c49cc5cba98203b2db92efa53fbad990e29004a92203a5c69c8)
    (by decide +kernel)

theorem part_2_3_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f04c5e1e098bc3c08b8a6c45c2a58fab92159b6f9c7d9a212724c179e4ddd1b918d0658b9aeb922440af55fcf3ba13ed86c59b92194aa2a180a4a589d05580696bb7665b5e70c5cd316e6ea372b33e9389c5a60bb314b057092a2b78d99559513b244746531714329967aacb3482b052006a4529001d4c7360745945a1978eeb3544dd5f362ccabbc5951e83396a6e290c960516ad41b7fc5cd6b428f831ba4145a6767d084c96af5ae0fb362513a69be7c9ba5b6e65145a6762b8b680cf5680737c814c6a257345a714ae2b66708b272bca6b66708d16abe5a3098ec3d3d3b00e4910688f6cea9c6d2e98ac419d999cdfc7992e215de2f984c761ead61d6550516aeeaa72cbbab3cf6350ef98cf22eca9533c94aa461065a15a9e1a67e48cc4d47af60c5c934b16743c61925536c861062955db0c84d88958d2b5e776c88f5a1a2d13b227936ee48a42abda55085152b1d9549d06f575981e4ca86c4e2747c5342d89c4eb6c5e1743f2c03a680e3db68ad2714b225451050e42e4103383caa8b4e19d818d9e5062aca83eda7d48aa8b4e19f874e0dc8)
    (by decide +kernel)

theorem part_2_3_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f6fa3caa3ba85c659f9b36bccc6351964e53bf0d8f6c2a6989a65982eee843c3138cafa5c5d2a8ae954638ed4b356613bfe6b2609cd309d322098dc3ceac30b8a0a2a5b99b3ecc84a9096eabb897125748a44ac4836bdb39ae2957ecf9b5d8f3960c315a5de5e33ea334a293aae984ca2d5ead7f2933524cd5a4e2971c2079993059e6de5dd99e53b569106d8d9c14c1781d9dd55c52175b99970d315aa62669c19651311adfd67352b1efb086d15a557284)
    (by decide +kernel)

theorem part_2_3_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
