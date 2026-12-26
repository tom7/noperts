module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 66 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_279 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22528, 22784, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd09323cd821bf79f8e91ae1a4538abebb7a6d32133074afc7b4830cbd3c6476f4601cff97fa387aa472877ff3ffdff8eb99be46df06f69041b59e4a4a9bca715a5b3c830bb3474bcd37f3ee1791590267f6bf8162dd6ab4d8e6958710263567269a38f6906195a0ce59f3923c8156093f77e2aabd2dcb0eec0418301d7155e9ed20832c031ff4ff65dceeb6b7e59c6680d4da597b89e6e3da410650e8c6ded7af776386a929879041744d1d2f34dfcfb85e45628089fef7f8db15b5b269b790dfedb72d39b6cd0bc46edebb2970b5ed20c41b606afe57e9aec77875ca230b30473acb2c82d1c71ed20832c0577fa8fedd8f8e65fa5c8b425cea672f5594d1a052e35e5b72936539ed20c41b56bcdb2a31e0dd6663a8d0f2082e9119db0ecbeccc7d19bd5d9740de40bbec28f40ce7b5bd3d88f185d3fa0026bfb75a78c940e17906e80b8468a8ba1dd2fd07ba3f720c5030c7b441776273a7b7f927bc248d1abdf8003723cd2cd4d7dbb36c91e30ba2028ff67f7ab67c216ec338b70cff4cb7c7bd1ab1ed2083290a7f97a66c348cb9348ef20c2e89e92dd66279154f4c785b31ac30157b7e4d017906e8)
    (by decide +kernel)

theorem part_0_0_280 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22784, 23040, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a126479af713dc6dbda5d1b52c3ec2f2286299fb3d984b5055af69061948641f011e166906acce8ecdccaca525c74f93c0de40bbca0a92583adaaa6daf2f80bc8374adddaa373376ccaf20c2ec0f0fbbad341bc8aad09323cde21d4064cca5526d9670bc83758)
    (by decide +kernel)

theorem part_0_0_281 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 22528, 23040, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100d13877f5305e45601a270efea60bc8ae984d911187d35744ac5b83a5a0bc8377d8d5ea1b4b6f626311e30bb17132ad9dd90a1b4b60bc8375c0344e1dfd4c179154173e6547855d9867310a1a5e4185d4c70ca40ce7b0b5059e4185d65059f650f55acc67622870f20c2ea3c8c86aa66cf1d1679061748c095b327519dcd8cc478c2ec4bb75428baaa3c4c99e4185d7135fb792a2b3c81555ed936d273d86b6e6e95fa5e53c830bba4b1d592dd340bc8375a5308c816a9194ccc6d161e4185d2b5d16618a3625f9c80ef20c2e833e9c0c57617edaccf20c2ec4cdd48bd1f4b479061759)
    (by decide +kernel)

theorem part_0_0_282 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22528, 22784, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e35751893f76b5df89dcea224396bc41761adb24de30ab0133fdaff0327993bd22eb8738cd217a952dd19b42d735bd736d6bda418836ccfbd49bc4155ded8bc8255430127fbbfc57a1b6fad096bd7450d167ee0e28198f6906196a82ba1740bc4ac031ff4ff66046b56aaa21a4c39b71a257ff9f863da4186599e7a937882ab844024ffbbfe2d0de02d3f5a5dcd5ecc38dd8d7852e56bda4186557eae8b553586caccf20c2e90fdececa3714479061744)
    (by decide +kernel)

end CompactNopert231

end
