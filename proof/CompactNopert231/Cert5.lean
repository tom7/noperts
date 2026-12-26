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
    0x18f7616d4b1c8989c2ecb6290424b46274c0b1a2cabbf075c3c2b22c08c0182d5a4e3b62c136a61d59749ba18bbb892d89c2eb70130e0b4f4985302736ace1775a16169ca17538098705a3)
    (by decide +kernel)

theorem part_0_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 8192, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x444116aebbd7ba161563c0c69359428516000b51ebb062b4ba0b358a6f3250d5579ef792c7aba5c52175891c8a0226a6150c56974ce22477a8c335a5d631dd43803e026ecc98ac2eb830f109d18e6b9c50ea0d395c11873530a862b4bae16218230aaf9659a794335a472c03b60c6936244028d2b1aae773c26aaf9c32ca6b4885c92075985bb27b5877855c920760bcf51a4d262fb0cc349ac1048cd20c042a4f7fc9c8f9eb9bc5691badcafe3b150f08b8a46ebad5904e6cb442a38ad2e84f6afb50141694ecaa4006ec2e98c16395c0242f8804952fef4c5cf09d48ba3638ea81b16a486d804b8ef777243b2ff38d3c9bb5981ad490ca2016ad66420ed4afe62220a1fbc9eaa5e4c2e0a48c36b886e180322623560d5bbdc327ae13516d62c5a472b50ae2cc6424e41c169767c4781a5f7482a373406f36ac24cfe3b0d490ba201966f154693220c6ed50a60c2eba61ffd52b30ad2377f7a055e18c2938dd2a025a8f3c6c744905996a0a0dd9058c32c23039a5c75ac286e1af18e055b50c5691cacec685e5ea00192d9b7548afa91308001681700ebf88eb5bd63cd3976b29d278e8c6c5c58938c41f5acc948151b4b70631b11cb0a856a4baa45e8f0219dd29e3b058b53ac2624169e937b0615a54926d3bcd905ab55a8e0261c169ced02a8ec7151c4eccc8eb7a978c26a95911506d10cb0c6d89cc19538098705a3)
    (by decide +kernel)

end CompactNopert231

end
