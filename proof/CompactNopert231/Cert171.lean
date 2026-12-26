module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 171 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_77 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1b15cccaa3b3bca59c5ae8f0daecef3d2bea59c1ae87275dda1eed8b5671819d6f84928667c9a76b8096958078cd662cab39eda7199952b834f06b8995464c5e94f534e2a988be0ac99dd54dd279ea726e01cd38c1129e4a4344d64b0b9a10d38aa7162014e13a77eb74b00adb25eb0b945069544d38ca8c257f2ac8b199cae8bde4459c55113d24f849f048ad25757d69e1930cd149dd2ad962bd3db14345677457b46d8bc3d2aa03262733ad374d598d7ae9cd13aa5a892f6e6c988dc34eea4ed2ef5e672bae59c1cd35ee9b590f9370e42ce0ac5f764a3341ea9b9f5d56f7ad4832a342031a3079654cb9e8c7179958a91e907099954853da5dd36c4c7b6e779579989785734e0e696d03446d4fed5ef48b58b3819d4abf52f043da0cac27233b1a5f673a32c56aab7fa9b9b7bf8d2d68cce675c721a9dd67cce5bd594ae205fa65e3349cb2f1c1998ef55ce272abccd9fa7384c32ac52357cece8cb1b8c2b1db1e29557d6d9d243c52ab4131d879d1f168e2b4aedd7c9add328ad2aac5675a29d91d99629395fe66329db95b4e4edc8a78a4afbc5f16e44)
    (by decide +kernel)

theorem part_2_0_78 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x44761e6d6aa8aa834ca21755f8d99a4921ac591edc12521f665acfcda12a515634beac40f4f960f2aa4903a37ada3c2026a56e365d737166902ad2e4eec1a860555745b4684086cf43790b705f80ca9452305af2eeca8cc3c6ea81491baf24bd6e61954652315e66c392920943c9f1b48a8f1e1e04038d6903ae0a7132d3367c12c9b7125a17e6ede5f764b34496bbf3636d2d9c265fcbaeb73320f8fb6e62e66eb528ad489dd11ee6af30a4b4aef8d9c6774ca4b4aabebc1063925553dd6d8b1127b778ca9452ec7db7c9325aadc14a72bc57cfff68e3fdcddb31e07252412a89b9)
    (by decide +kernel)

end CompactNopert231

end
