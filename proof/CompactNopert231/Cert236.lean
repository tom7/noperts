module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 236 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x149d1e98dc554275b13841b48ac0985c3cd4f515155718d452cda774644de74fccee695d99deed46336d902b4e51bb13fd326327f49e52cda7758d905dc4315e052cda774b1e12c38d3cb983b8e44af7ab9a6e69656d6787a6532cda774a344dac3e4cb211a72ba1692c8b2227547018ad399d50ecbf04d9071e3bd65cc84f1643f7bd0028ed29052fe2f4a5dfa6600d160de1c6cd9d434e5202559bbdcfd6970469c82745e5da8ced02aa46ae1aabef815a51aaf5741312ea69b54e473804c4e1e7c8f9286d28d4e7a301c4e1e71ab45d908b7893698aebdb8411966d562faaeb38762bc0a59b4ce75119fd84d606b9de5c181ca18c791f473ecc64a0092ce2e69ad6d1606c5422e12cf12bbce1c966e3b8e68bc52efeb5435dd9f19c39916c6576934089782ecd38b892be88b334a666a7603a98215cd33aeabd2d26d5042cda671d5b17297127644b5ace600867d54d3839a5b5b58dc7d20cb3699d2a3176ac8ad3aa32bdaf4f06469cae936a02c3380d99ef63b4c475c77edd2502b4e5556765404ebf5c662bc037b1513b4e51025cc8b6876a369ca0754710)
    (by decide +kernel)

theorem part_2_2_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x15c4b15843c50aa8361597cc3ac6067038e2d2bb026170f32447fadd1113ab8d18d0f3a7159caee5653c43d9c5672ba9b38ae832238d51a6702967140e56f668665c334e287536a19666aeb48c4603951f5a67c022ef873c167130e531f2ac67fd421db4a6272e00855a4c421785a0098cce628ed55da0441793169b461f2438072ce2e3cac71b35ee515d65098b389daf0e3157705d8daa96614b371dd7c132ccd2a3899311b50f1d698cd2e5cf28a1ce10ac1313879fa62622d17d31f1201e3328dceebac9d9de59a292687df6814b38b472b34b72c749bd0b388dceae3349c2d796594ec1471695c62a319026270f365bf674a6d266e60a4817a9275ca282ca172ab9ee206b53018b1599dd0c65b14f777278372dc068ad061ca605d81660006cdab5e6f67139770e95f8051beac5a363392cb2b9c270466f57dd02c4c51babb73144d063778c2f308152a4062ce2d30ed9529c0fe867b367dda33315da287296e0898e5633315d88b4374941197e2ce272bb2484a92b92cb0296711ba5f2c2a1e7a2397aed962e0086d88d8663371cb2c5496dc6fa967151f4f8b8ce94cd135a2e5ad25a47de235db415601cb38b8d2c510)
    (by decide +kernel)

theorem part_2_2_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_2_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
