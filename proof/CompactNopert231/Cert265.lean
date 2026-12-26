module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 265 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6ec72c29f1866b4bb2d72eea40dc9c2866b4b512c6f99148c29495cd6ac31e189e95738f224bc2948364c261416596304aebef072a866f4bb6abe2cd20669562f84291a9017356cc700ec5d27070700e27a46e4869dcb10d0c78627b52e4e719309890590)
    (by decide +kernel)

theorem part_2_3_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 28672, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x9708afa4a901a79f0095e26ee98ac6195e9fba0fa4d32185d7345de4d1150d376c990c2ecf9d148c2ab8998f91e2955670fb6d81b81a54c4e176711a4d79481e91188401fb123437a9cde84c8e30cb3b517c6224e35518cbee59606a94d469385d685638bddd30082cc24e989c2e911d573f0844c86abcfb9f2102e268a38ad2ebc92f62a9eacb1eb61c92175ec77b210e690f02b06491bb09fb4b30aa148d56453c8693516ddbbd40af2226470bb1d473d23ca9185575d31a4d9587a1246155bfa8c8f94aa46155094e8a331246aa9fe10a4ea93657b688bbb38b0fd82b48ddb5a05c251270aa5bf6418bf961db2245cc1735a6443bfe38cc3d864b48e5a39b3d590d0a25630bae479b935d203376552c385da725f5348c4ad8997006eaef8ab3dbb5202a489dada8132fbcb18142f49dc1af3998d30f8da18816ad5c6877a86c30bd8977a9835976cb8817b52e98d3352575840b15e035b4e55415ec98a8e30d9002721c5e720a719131385c8d234365828d080fa2be60a4e3723a8d1bcd4518b3d34c0a2624ee4ae9dfc51130e154b098905a30f9da18826ad492539a)
    (by decide +kernel)

theorem part_2_3_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨28672, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x176c19826bee53db63c58975e9f1a2aa1654d3259c32b2faff210357ae8be7aa62b18656ef1865590249ced5eb4065bedb062b49c7695a5c18ce5ad040ad2775c604cbfe8518942db0074b5616a6cab365c87bee838b1276a4a8c130a0b473e7082d5a506d9a)
    (by decide +kernel)

theorem part_2_3_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x61bf022bf85118e778e24b45eb49656cef48b17ab16dd784c8de8e655c9256c6bce5f562c6e1914d54325a5dcc6492a5ae6ddb98c62bfa064b4b51b7cd16130a0b25b5535d20685954b27a1c8a63356badb03d73baf3b22a6517965d66133ed22f4a80746451e9927942ac5f1986416e3a264b0babeb19af49e3476ad932785c9e7397f1e69824ce4175bb1bc2f81260554c9e1753df6821768650b5433495c9fb3a309890590)
    (by decide +kernel)

end CompactNopert231

end
