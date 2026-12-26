module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 56 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_226 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e355a1f01a7ed171bb8fb1bcab865aede4105d54f8bb12600660d7ab779041744)
    (by decide +kernel)

theorem part_0_0_227 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x514e91a392496651f9644cbca55b790417525ff0ead84918442ed7bb69ab22de4105d3800913206e2b503276b1ee6c9cb617904e8533f56f18975fe099826b0aa74f2082e8)
    (by decide +kernel)

theorem part_0_0_228 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22496, 22512, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x65774bd81ddcbd8baf3a44c44a13c817631a3b146eb27347185b0ef4dd05e41bb9605a0e7ed8b6bb350adeeccbcf617904ee2719f3a82d23b9b0a397d1d48cd91e20ba3a0cd20bc6ab53bf2aef0966040e180eb8aaf4f2082ec5d4c2ab7864597e95a2d726a1282f209d6ae7ad4a379b89af6f9bc3c820bac45c4c23a9d9cd28cf0a21b664a0bc83757cda6b23adbf479a0c1a8197904177aa0a9bc459c9509afb766d923c4174ae3372e39b60d4d5ba4e61e4105d9e216f4c99b4cd77338e27902eb4aafa77312ed61b6c1eab544bc820bac5dd9484f2eac79d4cef2082eb0531dc9e8e9923362692a30f2082ecf10b7a64cda66bb99c713c8175a)
    (by decide +kernel)

theorem part_0_0_229 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22512, 22528, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x623761c69e0cac8a892594855a0bc8276f6f74a21d42f22be6000dab0da754882b8a99485e413be640036b619a6ea420971498e82f209d1a304b0e5ad4f75d3a0a70eb2b71617904e9f58aa54806e1e9b36a9a411e20bb130b53534f3d1d2d3bd4f21e4105d7165300ea76734e3442b86f99282f20ddd8e3a9c6b44c053f53e3a5585417904eaafb5d13b59bb0ea54bbc820ba7126875372c7317351e47027902e9c49a1d4dcb1cc5cd4791c09e40ba7126875372c7317351e47027902e8f58ae54bdc7ca4fedc3cc05e413b39e297aa2dc4936d59e67047882eb46fbce8dd79769dfd8f5d06822402c8f105d6078f2a84793a98d9ea743c820bad86b4bea35029c4d311a86efa762de4105d23a0cd20bc6abf561008ba3b06bf3366beb6e9b0b23c41762)
    (by decide +kernel)

end CompactNopert231

end
