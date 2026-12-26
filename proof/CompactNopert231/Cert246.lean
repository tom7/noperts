module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 246 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x22170f5eabb85f03d136b15a48d74d19e7366515a55f48ff8a95392d25758172cb658c41111599d8816270f1c5fac9922b55fa476a9c56955cfb7530ce1f9c412335a4b2ac2dfbcb922732b100585c3c3ab036ee4af21aae2d2bae291caba4db5b1c031a712bb0a9d4e9ef72ef10d1ee6e668e69c5a59507738458ad56b27dd8d416454295cb3baadbc0fe357d6ab015f00cda6276734e6292d4c740afbf4ee42c5ab767517bae817ac9572cc474b8826270f42d3d4746c66ec8d8dde1d6ad78fc4fd00b6581e3059c60e59b56e7065718e26516e7556052b56ab600730be06aa4d62e315cf663190b929d2e4ef0a2cc3af827157065d2773459c5a695c8f88b646d6518d31a6d2bb0eb61166656aa1f94e662aa8c74f8188a80dcbb84e052ce2d5caf0ec73edef042ce2674b7ace026698e5ba81758c062b9ab3cad66aee9215c75499b2ebac8569d546af8dec41232c295ab3ba2dde90656ad5666ce115a7551a5f7c6f0295c655b35839da14ce6aa0b884)
    (by decide +kernel)

theorem part_2_2_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130b87856d788cf14aa130b878fe478d8dee298e88e29a9601c716a4d2a83ae950e392b122ef00eb8a4eebcb6345541c507335f37c3d85c7915b5154cd8d149dd51a0989c3c5e7d11e2954e2e6d8cf14aad3156184e2b357e9cb70afe01cf16a4d27d42f34ae0ae8869c54e0dac2a33b504732cba9a2d3ba24c90f95d6e4345a77427100985c3cba3127052cea628e2d2bad357a6d3ef48faf918a38b52594c1711d8bcf3a164162ce27755b11e791ccb169dd3d6ed7720752154d1695d2a28bba9bc320859c46eb5d74be6cc950f1695d524bc31bbcae0859b86ec6826270f1e59654e836a54eea34625998d2d9eb6a0cf4c28869c5ae7199c52898219a1cc868b4eea887edb57ba083eb576e40fa7e03167169876c691ad66636955884)
    (by decide +kernel)

theorem part_2_2_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_2_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e757ccc8f14a4f4d826130f2157addc7aae295530984c3c67d910e2649e2e557dee31e01a36261b4e8c68e7071a669c52706cd42e130d8783b9c22c569bb9f62bf6b1c4e65520986c3c64ad32c5d904345a76dba8ce70b38669c5372b9a85c00983c3c5d7490da547dae7160f8cd0b36a3f2d9aee3f0843b4aac6826170f39424e1966d4b898d0d9aa75234a356210220f0f344e231862b47e2e7e12b1aab6a948aca477fac8fb3315692caab5b7a315952e56ceaf8d1baa719acaea05da2b8951ec3eda9edd8d1ab2a3f37d1f2a6d2f6d908d8acaebd6257e9b1962d5baa2f062f2aacfbaf75d3b49ccdd315ab3bb8af38a6d5955712b8b58f24a3a554062c5ab6bcdd7b697b7437c5c8d5942d37919c47aa0c9e6ec82166d5bb1583179557234da26d7955c687a436acaab8e708f34f0657b4eee72d44d595569c211a)
    (by decide +kernel)

end CompactNopert231

end
