module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 88 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_410 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 23552, 24064, 16384, 16512, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30129f5b99d8ab803c623017b46eea1426985e35606fd7c16f74ad33b0a90c9cb52a1ed20c32bd50cd1db2503855cabbc830baa0)
    (by decide +kernel)

theorem part_0_0_411 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23552, 24064, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd09323cd802e7efd7cdb5ff7cbe79e176f2e793b87dd76f598ae8c26f7b4830cb01a7f9bfaa1b1e26d2181a133ad21753ceba3a18f69061943c9bf486f22ab424c8f3602c1fe9dfdb5344f1fdddf4d9bc9d7aa2eddd22e7d163d97ded20c32e684b3889de3af3370f1c45217906e8c10ed96a4d1455d4f785405e41bb1c9788de4551)
    (by decide +kernel)

theorem part_0_0_412 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23552, 23808, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4070ff23fa27f8e7d6d0c0f7cae9b210cd9e26743c6bda41865)
    (by decide +kernel)

theorem part_0_0_413 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23552, 23808, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3424c8f3730a6aa36c97736330de40baefac5e41aa927ca2131ae61ce8e45de4185d04f7f2e72e8e2b84e2547284bc830ba4de3a25db17f5ca1dddca293a48ede4185ddc1d78667581759e8f723c61741)
    (by decide +kernel)

theorem part_0_0_414 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19584, 23552, 23808, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xfe37969f11685c11e1578ad0843ceb2f47ac7a1f037902eed589205d8af644461bc81762daaf576e899394facb9f405e41badf8d0b135f760bc8abc55dbc8452ccf2bcd23c472f20c2ee72ef14e178ee6c661bc81762cc60584d6b986ba98b723c61759)
    (by decide +kernel)

theorem part_0_0_415 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19584, 19712, 23552, 23680, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1fc682dea4221c8f0aafe3416f52110e47855343e717045a770370c716a7f93bb79061776a286204bf1c74dd69ca3891bc81749b743a30b9bbb952c93bc830bb170009d3f39ac9d4660bc8375bf1a1626beec17915eba1a889b438d1f729738a2190cb1bc81752e6348353bc53acf47bbc830bac3f1a1626beec17915387857015b6e9c2712a39425e4185df589e2a7fd7b89c94b92c0de40ba31cd1f556f5e5b5e1fdc2f20dd891fa75dc91bb2557906175f5d1f513d19e6d724b59c1b96a0bc837414af2d775a5769f07626c8d65e4185d8bc2005b28fa3495fd29c7037902eb)
    (by decide +kernel)

end CompactNopert231

end
