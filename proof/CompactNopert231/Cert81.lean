module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 81 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_361 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22624, 22656, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18885e6bfbd7ce48f2055ab4c1145b8b16617428290246f205d71c354e9490761b6f176136635d3c830ba99cc16b5f0e90c1f6c836a6cc5324c7906174e06e16383a55032365990a8ed3c830bb983a2a56ce29139a8f23823c6175843866ada025995afb465a6f7999df63c830ba7c7a84cbc4a4af2cd6cf784b4156f20c2e93d066905e355a066e6baa09aa6ea0cb34e2b511dbc830bb141760fc712bc8154c7b8f58384f53f58798c73be9bade4185dd9da8cf5cda2e4477a5c8b646f205d2b5d897804d4b4be581eb1aa74f20c2ea2880cc93400b14b5968c34daf3b3c0c7906174e46d56363894eb236579128f53c830ba46d46d314b8598ef38f4dc99237902ec5908b905e35568cd24b2855c48997b2e2997906176330daa05a3bf2d4590e43581485e41ba9b3c05b5ece66c176c7b6a2ccb326c79061754573c40022944fe38ef25cc5ba23c617569f36b287c199d8841b5f503d3c830bb9851cb7b6ef5de5c31c95ec6a86f205d057f2d840b35abdb95aef20c2eceb9f61cd5bb4e9c5519440de40bad106ef9b3782febfa9631ecd34c29e4185dd31e594b671489cd4791c11e30ba3424c8f378b200fb65b21a393d6c65b90bc8375f5e4929caee00fc274d84bb217906e913a0cd20bc6af15a3cc87b64da94d11edb00a1cd85e41bb1a)
    (by decide +kernel)

theorem part_0_0_362 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22624, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5568c5a318335a258f7a2dc2da13da175fe6bfd07e7ebcbb6f456993bd6c9227f7b446c0013f079ed20c328)
    (by decide +kernel)

theorem part_0_0_363 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22624, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20b049bc42346a918f50a5c92c2dcd52b01eb6555dbc830bb18e0ac6d4095883be1ebe9ccc4c21a3fb28f25d485c79061748)
    (by decide +kernel)

theorem part_0_0_364 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22608, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1092b9c4d5bb05ed55c42a3e50a09e19f795d7e6de362de4185d1ba2007df3a54c63f535e15512197b67f15f16a0d1669a5e8a7858f20c2ec1760fc712bc8154fcda5365c121d5c4cd2679e14e8338f20c2e9efa932843ab0cc33988d0f2f20c2e84b6f23629c6c6d0ace621434bc830bac8ae80be746d3a70bdaaee8801f7ce95318fd4d785584e58d9d4fb70ed0682f6abeaca133365990e8ea886dd45282f20dd44b51720ed6468068306a065e4185d8c8e614b250d4ccab954edb4bc830bad0110d1a7f7b1305e454e6d9d8d1bd4d64595c8e8f97906174f7f5099448655799799bf11a86ede4185d27eedee19a8c3d18cbe3d46cbc830bb1243a7242eafa98c7cdd321e4185d609b8b82348d20d5c00995abb197471b1d7cdc8d94478c2e88bccdbcd69849c97a29bb49af8f3d4c7906175a)
    (by decide +kernel)

end CompactNopert231

end
