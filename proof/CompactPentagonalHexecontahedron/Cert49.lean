module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 49 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_109 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 16384, 20480, 16384, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x2d8cc04f518800b391682ae6b1d96a2806e89877c700d4506799e41ac9dce5b42172952cd82989d5e0e413a3696e52b7bc0537d305c18b686577014c45c38d2dde215d676c9b172bb0679ce5b3d0b684c3809769748d2429e80218b0eea6e4106203d15d06f4e2a17ccea74a8a2e6f002f90bbfe8d8ae283e73a72f7305720e68b1b10df05814124e3ebc168f3ec17c32a713a942d77c14c1cafa9cc7d774b7a0a651deeb3bbcae668055a17cc10b518802bb968e965e59a38a80b5a1c03916a8a1100166d22e76648d5d005596a3)
    (by decide +kernel)

theorem part_0_110 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 20480, 24576, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c6620782d8cc10f05b19821e91611db103c126b3e82691e31d3903c126b3422669d39195140c543ac93d546d451d29c83412a1def844d234bf69a198219748caa3600b6b8b39809d23db094316038f1619e76e24e61e5a463d739602de70db8121c3027946d82919bb4448700b3443d07eace58a61858704ea723)
    (by decide +kernel)

theorem part_0_111 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 20480, 24576, 16384, 24576, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_113 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1899389e)
    (by decide +kernel)

theorem part_0_114 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b192b8e1e)
    (by decide +kernel)

theorem part_0_115 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c3cae38782d874c9c4f05b0e9819e770b627103c16c4e0879df610424df044c16c5e0879fdca6876ced225d205dd313225df688f9604810937c6e0d0284931b8f14141588ac4bcae2063779c4205373889e858c83bef667d545313205de3048cfb440451a8260c50137c09e4c520814df504cf3a9294616fdd2e92d096abe2ad5392120ba321659531a0793805456ac073c5652f6c8365090662ba625c55b2183bcb1a3b86b160c86ec662ba62125ad285f8166b538906672f1589975c77b5f155080959b939cd52162027ec02babd8a5f0ccd862ae5ca3a1d2a39015856a9d909d67ea1871472119d0a41499f6c1f82d4fd5972a0a54e3a39859c9708a0a86640bb27e20448457ed831cc15a88fe1ab2aeb72daf4713f0f4b0ca8f02e871c24c20537da0ba7b4b89442ac02ab4f74acb30d73ead109586e45a470461bf565656e3be18a026fc82684553f49028a08ab97ab4ce50e51502ecbe6301959d0d5b5c35f76252afd5ab017cc34531a7143f56555924bccc50e501557c0c28435acbe287388ab8da32a0b05528be286ac8abaecb946ae191565b3beb7462c08ab6b63bca5aa461ab577a8d5b0365c65b4c8c356afb929d19186ad584d354acd1ce4ec38b288aa527f8c6ae53a55a20b6946e069421111a)
    (by decide +kernel)

theorem part_0_116 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
