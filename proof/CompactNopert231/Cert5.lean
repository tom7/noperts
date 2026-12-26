module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 5 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc7bb0b6a58e44c4e1765b1482125a313a6058d1655df83ae1e1591604600c16ad271db1609b530eacba4dd0c5ddc496c4e175b8098705a6ac4489a41b5660bbdb24935615538098705a3)
    (by decide +kernel)

theorem part_0_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 8192, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xfc37ffe4642adbc32e490bb1e06349aca1428b0005a8f5d8315a5d059ac53799286aabcf7bc963d5d2e290bac48e450113530a862b4bb0978c3096f76aa866b43ac63ba87007c04dd9931585d7053d6224c56aa0d395c11873530a862b4bae16218230aaf9659a794335a472c03b60c6936244028d2b1aae773c26aaf9c32ca6b4885c92075985bb27b5877855c920760bcf51a4d262fb0cc349ac1048cd20c042a4f7fc9c8f9eb9bc5691badcafe3b150f08b8a46ebad5904e6cb442a38ad2e84f6afb50141694ecaa4006ec2e98c16395c0242f8804952fef4c5cf09d48ba3638ea81b16a486d804b8ef777243b2ff38d3c9bb5981ad490ca2016ad66420ed4afe62220a1fbc9eaa5e4c2e0a48c36b886e180322623560d5bbdc327ae13516d62c5a472b50ae2cc6424e41c169767c4781a5f7482a373406f36ac24cfe3b0d490ba201966f154693220c6ed50a60c2eba61ffd52b30ad2377f7a055e18c2938dd2a025a8f3c6c744905996a0a0dd9058c32c23039a5c75ac286e1af18e055b50c5691cacec685e5ea00192d9b7548afa91308001681700ebf88eb5bd63cd3976b29d278e8c6c5c58938c41f5acc948151b14facbf2b5706162d499548bd1e0433ba53c760b16a7584c482d3396d20ad2a4f5dce2d9316155a8e0261c169ced02a8ec7151c4eccc8eb7a978c26a95911506d10cb0c6d89cc19538098705a3)
    (by decide +kernel)

end CompactNopert231

end
