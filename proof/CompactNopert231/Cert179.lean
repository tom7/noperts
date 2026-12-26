module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 179 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe9d3613bc5520d53794b07b4f17009cd6099166d4bf4cf1a3f9cdab2aadbd012b4153912962d5bac3562bd883cee058b4e575d69ddc560cd38b5d2d78a36d73d94ee52c60f75970dc5930cb383dd316345544cc1b4e513bb323dd8238e553848d3f83bdb5819c5a569ca17739fc26acaa98e56ff84d99caeb7b10e4d4cf9a162f6bace689948b38b5d7100985c3cd5d96e3bdd242ce2f6b998c9b5906674a5fd4c7175aa0092ce266bd93cd189c2e2b42ce2a80c66f9514ccb89558b39b54298a245662ba5663402513e62854ce2675c4d7ad25eadc742c5ed73f18cc044aae1a91fda945ca59c5ee93b9ab340ae98250b36a9eac661313878b6e85f5614d382a472d507b3f6d3c2e03cac84cb5fd01269c1a5948cac09343eea40a59c4ceb519e306b08df152d046f321e86e965390020051cc71d1b90c00a8cdee398baa2372bcbd4c10b3899d270e58bb839c4c575a7ec25b024b28534e2574a884)
    (by decide +kernel)

theorem part_2_0_105 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2e739b427c4c16ba2e791988b17ab13150df5ea60858b8ceb4972c1be2555e8e277b0d2172c42de01017a8aeba9bc4593d56a1731164f54b591573c0b0d27955297c56e7047c4aab89a936dcdf12a5f37ce33463066b15992ec6343ea3c8b17aab04ef4658bd52717145b852c5eaa89bb1a85bb34664ca18b96ebcf684f885566f7177109555b2c60a27815f16aca1b19ace2cdd5945e553eae65c775ca7383da571d9b16c3d17f1183a4a0d74815b1398b28283f221b5c71882362b316549cca06e5975b029a2e2bb0e690f49b40dfb6033e272bac79e91bb0717acaea6826270f33bb65159556775804cba7244a5f8436716a09e80734e2f716d6978c234cd17a9ea68a884001cade9a942afa99ad0e45068bdc595d6e6761939a7358bdc574960c892a531fd50601cb1719d095a83464f6d66052c5e6754f2ba4b643085945ee95a07be48593d568948332ce4a9e02a69964f54babd64f8955710e3ab71962f55a8a0)
    (by decide +kernel)

theorem part_2_0_106 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c4bdb99da055695970da31a0c317b4f2aac96aac35c36a82162f69e2eea3386371f6ac6a069d522e1a64a948205ab33a92a1924e212968e31ddcf1695d3dc2004a0e13814d16add47e7aa74d660a570f92990c58bdab95c41cce109a754bf84ed0aae8a7e886b3046c4e573aa8ce11708c60cd350ed285d2e3ec96d0abc92c0ab52034b8ed9ab305d293b52661ccb6bef131e2d0bac9d275ef22635b018316add4a9b99c4ca56955035e980ea84166c567286d710)
    (by decide +kernel)

theorem part_2_0_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_108 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
