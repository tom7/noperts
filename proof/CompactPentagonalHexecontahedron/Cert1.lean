module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 1 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb631f0e16)
    (by decide +kernel)

theorem part_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f89e)
    (by decide +kernel)

theorem part_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

theorem part_0_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7a3a81839b1f2e2b6341e40c8058775ca4b059a0761d571f68c4e4aa1d00b56006b2bb6893c6840ec3aa52630adb35432212ac8926b0019a36e801481da256475f81961c67d54105d8775809046c03785c80941ef5dab23af6b82ca720bd560c1dad14d0d0b0eaa9298d7300ed02acab55b61a0442d59124346d36623d767003a54fab93ee8b0b44815819e4dd990271b00d430b0e01d548bde192e8e40c2438075418268aaa8baa6a2e41c00ef038bc822c325dcbfb4643008e7058995c568bca1e86a4f949e3a46ac5b7339c80b2f5d9c960574da51bdc165d2e9cdd8e488ef404ba3d6e36aead0da9cb6f403aada571b8f6f6e44e8e64a2b785f97d4dcb856e9391db8b0402d8447b191c482cf1c67bb2d205a33801d8784861dbf957162402a93e6429f721504243aac3431c78c62438200eaab25a925937202162403af8eb285b899f6132d75c1090e19dc5725a4b63122c10075a9e220424da4887317a0752c6d6c75eb4f027c560be9cf114e6097a0547e2640424f0805b3e9830424f802780788482343a1c6e179c36e5132cf077c560be0f9090478c7055ca02c1890479c1855cd63c3c419e5e9171c14d1504ee6bd0025d3006981b2584ccf065ce9a2ae5c882127f00cb39d1860e7c702d9093d6e4be359875c626714adb120804b1733134a0216255949e39683e04588f9865b78ddd91a31bb9005946aa8e5dfc6cd09bc082c02c9d2ae9e51a75c1952b1dbab4b2c6572ca0a3b756402ca8e2b9f99292a66822d9d3835d4f01cd166dcba7d0cdca8b04ec4448d18de366490059462df0482ee982c918b04af2d49155100caaa263a32aed1aeacf4928589564b5d1b4882d1955e2a0b90283c42411bf8c60849aa488f7aa33fc9003e7875f1e20f98e4666239531f1fdfddf0e0609f92c84e0b63c20597ac81093e44134216c7626079b0b638025a37c9070c6d5b191e4a645030b0e09d335c788b0e1803a788b007c4070a282c6c42438200ec62b21600f0422e40247010b40b6382059a)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
