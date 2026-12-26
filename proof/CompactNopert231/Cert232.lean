module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 232 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262f0f04353c4a519da50bbff3a586d58556e82da155df842d5aaa600a912204b950182d599dea234650b550626ad5f2ba3413178782f85ad04134eaf2df28131b87b32755cdab2ade87cdae138657b55ffb6a591f95d7d62b315ee2cac0edad66b895505d795c6c9e6794b16adf6363323bd58b99c3333b3bd6dec53ef988b9662cb7b3fbb7455248acc17dfe8c652d69321ef148e5951595d53d3b03158a4020b0b6bfb39cd7c2ac5990e60ee622d5a8c50eec00bcda03b5e9dce2d315d89c729e5c7b69b4c55bd1b3c1c4e725bc16355a53d20b1699d512ed7e49369c2aee45ae1b4c15bb2f9c013178780560cf28142d3abf972c5bb9cd075529c0953e9de610192d59c41b6172b6707906cb50c56974c1f8b5a1b5c9131385d90245c3a94820a293bb581e2954b8b756ac113112bfcda38826370f175f6416ad5bd9d19db896a34e60bad4f5bae97f56b556ac417426370f3d2bfcece58cbaad5882f737562a30ea3d5f6205ab33adb3b7a8699546a4417da8fb71f1e8da20aff260e54dedff9cdb1309f6d347293884)
    (by decide +kernel)

theorem part_2_2_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1bdc3a9823461578bce93e18c434a7a34a30bcdf461ec27474a34e557ba2de8da70abbf6c0b96a061653d9a7105d9176beabdbd1b4e50bde4da9a1ec56755c72aab2b4945759ccc011b3f932e24ae3ab4735af2cb9a729036c4159081d640bdaa8045e1e6f5eb28b16056ab03dafbaca78c4195e8a520ad2ab8f2dc6ce542ef5753016f6b01d8c7a6ed7ac620dad5eefbe41b2d3ab5620ba9781acb183a4a0553c4174d74e0e2b31c2050bd42741b47603bcb3d66e4c04dbac6bb54710654f42d7b6aa3340b56a75c4f22c905ed54d3b4f427bf60b44a83215135aeff4e576c16ac4fba156863cdb652cdd8dd6cbb3b8f29dcd5903699ee718d8dc502e69dd278f4e6df4eef459dbd5146f352dd50ed72ce20db19397f0f6156d0aad06f421356ac4e44)
    (by decide +kernel)

theorem part_2_2_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
