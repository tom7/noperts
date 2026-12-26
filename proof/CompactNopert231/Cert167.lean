module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 167 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 12288, 16384, 16384, 20480, 12288, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbadc44006a0b72ae45c60b62277ce48019b30c3b4a9bda9286d6b77886d4aaf3cfaeeaacdeea50016d7689000c44eaa6f9699bca395ee9457ed660836a4aea2981e9588d62029cc281da5dea6255f5cb37a461b4ec845b47c1a857a46e96d2c2d09a413966954a4e3f928204fc02900b9fb92952a82cde91ca8fd5eeb91aafc017a5d30045f16c01299bca1976da7bb0bcd68f4942ec2e74d53334a04ccd17643dd823d25553528f632458806fa7729b987d74cde30cbfb29d75c4f365552a30089a46174c438d95d50334aa50b719192a96b802fcd3a74685fc64253379472a79f2b9728d479447000e3137eddf4d943af976f494619482b81a82d753d96305e913a45319785ace7505d305e91ba364baa9b6ec40bd227539896d8c1baae46a46275d8c160a81b05855f216f0998c4e94c8d9da8c2f6aac4e28e8a1e540b52374fae78bb5b0fde9f335e20ba796b44df8f984b52d0da88c8e17087b44195955bdbb102d8eadabd230ba013090e01dece2a5e30bbd5d16e3eaea47a46174207c5f4343c4ab8aede5f2a16009cf5aaa1e9409d29c)
    (by decide +kernel)

theorem part_2_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 8192, 16384, 20480, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x313888a5aab106d485d633c882d1aa95e54c70815a30a512c609850592)
    (by decide +kernel)

theorem part_2_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x23913d3db995ed1ba21998e4545ec67ad5d3b813da57620e53c65b98da513ad3aaf79046bc4aa651e417b5571e1c51ccaf72aa5c9d70d67b15ed563ebf84d39556a38dad70c6269caec47848b2659b55506c2b25749c667fb099a389b1af8072bdcd38ad538c97c9f37a15ee1baa0d85658e32d232b092d4b82f128f7111100e47b8e518b58b45b0d21592564cb00e369c8eb50b4f5aeb83e420b2b815ed3905290134d2b5c1e5cfaebcc11588f69dd1ebe2ba9cef0ae80c271c8e94dbb75eca356254809a699125bfd1041b4aab6aeec1b46256355b31376352cdca4cf196a1460ccf6aa7c648611cce802a4c9a561e4199057b9a394c3625c8b36aae112d6b0469caaaeb8a1f952a2b0e4b64bcac03b5e518a531073d8ea3b356a35e713aa2fe1356155b152fa985a754ed1249e413daa981b599c19768774ce056bce30cac4)
    (by decide +kernel)

theorem part_2_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_65 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x8e9a478a550bd55ac3108a26272ba79eb560aed526aef1b7812e5c061c5a928ad76679a10fb2b7d4f5954c9a71ca24703946d94d75cdc3739f9e8078b56714b8eb66d0a29389d53711cdbf46b3dd13975d1ec2ff86c92314af26136ece82ccba66cefd4e69d9116a4629447b5f33ef3dca45a913ac5c5b36c8b0acc9e7d3276cb5e90d924419618eaa428a952b611452ab9882755104cd91558d05c2d6b44332e4ec59e24c9a4d0ba1f6db897ed42d4abdf431315583dd166902e4ab131cc51caed88ab9250bad61e5f8c314aa2370636b65082d4aa9cbb5ca095927965c16f66bc7176a4e20ca9b4d4669adb3d12d189db676d636a42b8d5cd39)
    (by decide +kernel)

end CompactNopert231

end
