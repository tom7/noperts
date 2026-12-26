module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 9 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 20480, 24576, 12288, 16384, 12288, 16384, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1f8e3de5d629f5c08a00b0e9a5439d14f317d52cd016d6fee0058a02ecad4a7861197a0b746403b7a34486000b3456a2d77e45db01c35541931974d0580966f6b1d8d1b0045c0079f3991705d1975eb4515f484d88e5d190cefab65eabdef38196752ad875409434f0eecd6ab4aaa82645bafd41410f2068a655cad12ab90cc50cac120bc5b554cb4aaee953fc239ad05cd94a96ee30a6a116a910ba9f0c120934c8b544c986b98bb03d50ab35ec4dab3508b54c37353276339034d422dd270f2a157e6c5c6547a8fe19554739ac8d379d6acb5dd0f00e844aed336064f108999ce18c8b0eeb23fa1d8818a8b5439849cd15b46d516e908b338d2e560ba16025b34e68691d5b2aa8ee96c9d05c7257743c03a14f6d4187c5c520b680403b45c6173ae8e40e2c300763dc425d1e9316e8080764a39e24d3dada0b1fe35d9ede6ba72ac5cb30eba71023c192dda6d794d1da9a2486b87622aaf285bad3612e0cae25526ca161dd6e672d0d3afc4d2879a2c33a62807e5d16a0a020161612ecc9a80451ca04a4ca4e754cbe4b1c16e4023f0cb467a030b0e0404b2993472ac100fd6476e1d00b0cec8cbad8f3b9134a8058700ec7430d4b1251eafab852a1c58a0c025518)
    (by decide +kernel)

theorem part_0_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1c2d894c0cf3bbcb40c73cc18a160403b3425d0cdce59922ca7cdd46e0058a02eef04d2a32a55e2cc2e7da53016a95db3b1db946d59bc1335dd2b30c95a366b04335e6ba7669a973e492adcf54494e5998faee9552726295ae4ebcd0c01d71678b02378888b81c6f974c3218ea91c662bdb546c780b54c0400b366f3b1855d569840e697605a558f72a3899f6a968e4d8f1602d8b067a00166ce25989fe987682c03a99f56370cd3c8e2a1870b0eec03a49b54ef6f620e2c300764724993816c5e107ad9b29d2a0c08b1401df884d790e9b8a0601d1b16ee68800b37a41e502d8b08167110205b1388f91e642d877c570f2)
    (by decide +kernel)

theorem part_0_19 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_20 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb631f1616)
    (by decide +kernel)

theorem part_0_21 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
