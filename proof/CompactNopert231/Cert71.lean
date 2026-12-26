module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 71 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_302 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22784, 22848, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f36400bfbd40bc8ac569d168ebcdf1b42d0adeb217906ebae9f322e0ec24c00f264ac49a790617439054a725a0ef12e916f15b0f981f617906ee129c41966386ee485ee56e300ca38da65a80bdaae981d3b5c356dcf4e431a3a94dd585e41ba41f356d1322eda6d4bbcea1e4185d239f795ed1094ee5fe612d43a97b7906174a3f40e64c35a62d9b4cd21e4185d82e83c0abdf2da0593824b017906eb4ea4f11dc6b13ea2f348f11cbc830bb0825a3abb13746d184499ac85e41bb8b948c395eee2dda3b799118e88f185dc0245b4c8a7bcd98eb8cc05e41bb17efae8da4e6b76733c830bad64a13e479c9224f88b42e06f205d3f6d386883085ce6936a2bbb9d6b790617515317d56f187e66755d40e2f64134963c830ba0c5df6e1ad894664e5a950f20c2ecaf1a096f8ba5e5d33e8f40de40bad1819353d91119e40aa72dc334a8b4673430540879061778b1fe8a0a15acb9473147246511e30ba5470dd551ba55c2b259de4185d8957dbc1d321659a9b3c830bae1e0d6f63c367902af5e51b34b2389452af3c29f2478c2eb1f394d5537e94a4a12821e4185d18ba22d6311553cac63a31b485e41bb1661c2ab2da44b9d1c8b8de40bac836b73c9be678a64c4fd59c1887a19e3c830bb2fc1d42a7a72ccd9c4a8e5091bc8175a)
    (by decide +kernel)

theorem part_0_0_303 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22848, 22912, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf14cf659a9b3461560729c2d0ef25dc5c8bb0ff04505e41ba3561fd83f859b03a1a0bdcaf3bcdc31c4cd93465c8f817b952f1e96646254581654665c61a28b790617503f1971b98b4464e5a950f20c2eb30f0eaccd1cdaaff217b554c70e6e11265dba6f6b696a5e4185d42ee9e88f694d5ab759d43c830bb298671db21d31c75ce6390478c2eb5087600e749252319c8e17906ef159eec502c3d9ab9128eb5d394d85e41ba890f1c3c77eea17915da818e9a3cd05c11d0056d130b57fe0de40bab6a329a568b029fd8774a7b90bc837463102c967d8228e79dc5e06f205d706963aed391d1b139ae17906ef5d0e1f15d5545bb9c36e3da67497706f205d47d1734d6b986db49a77906176529f16c0da5fb23a44385e41bad1093ecc0ba05488db1957374abe72eec790617503b372245a7346b5ca710f20c2e893e481d20358b4b45d90d80bc8375a)
    (by decide +kernel)

theorem part_0_0_304 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16400, 16416, 16368, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x40344e1dfd4c17915)
    (by decide +kernel)

theorem part_0_0_305 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x67b01f1ca8b1600352eec53217b44eb39386e5074de5bde18e82c4536aab93af20c2e8)
    (by decide +kernel)

theorem part_0_0_306 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22912, 23040, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3c40b86d20957d8efb95dbfa1aac414bd194133666964edda6bb8cb8ae7b4830ca4c7d9dd099e759f0e85de4185d4fca7b566f9470ac96779061748)
    (by decide +kernel)

end CompactNopert231

end
