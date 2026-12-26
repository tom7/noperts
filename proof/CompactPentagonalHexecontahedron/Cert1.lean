module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 1 of 46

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

theorem part_0_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 12288, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x77bdd7325003c16adb534e63152d52ad0d2bc7a3058095a57d5b536168f5e0b00f4e41723940eacc848b0401d9a2127d91d794002c30278420bba65b4af9e688005870cf48a0d820d04eadaa48782d58f92ca3d2c9d00a991f50c1e4e8a0078745bb3eab72765180542846d837c6d8480bf3964f2817b2f9e1d192c9cbe419db32168207938871c13160c02b25078c625f005433a16ee950ee591ed4bc6004a7c75d298e8ad8200aebb4ed19cb68d5398c5614e36f2858276052df539c9b8a53cca2f1e87c74689760bdc920c65fc41a645e457ea1d1c12309e7de0a185f06ced97cd8680be6c643327eb20424d80c509979a989d1e3b4601d99a6c9b911d900a885599b6d719dc482cf11a000f4120d96a20059a38062c01bbb6cc54c6a563a35408d6c57304745ab207b487c1e48e04ea756cb63a2404b2469c6308d9e801e2d46f48826924e64a752db466ec75e0b00fc120d82216c6840b3458953290f05ab2105cc313d14d0631e1d16f0d20d8cc1f75fcf56c31f1d5a4aa13a4e679cc13e3ab46826626761e9b57c341ad08836216c6840b22647631da9dc8de5122c1007800468be8c2d8c0096816c6040b2)
    (by decide +kernel)

theorem part_0_5 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 12288, 12288, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1f07f35a10faf0cbbb61e35dd005467824e133a937e855e2ea13e950d73270c020aa32e89459cc94f1f2d2e7d9557161ddb4e85d22b50d5d0aa9c615e0d82a9d046eb12dbbbe3693fbaa3378950b0690d77ec5506b85b225ec39060e6b92bb2b5e4ed07454cab19b9a86aea908b0f6e1797d22d14e6e6a06aea908b9539551d986421d68887a114030736e9a4695a0c3090e09d8612dd50c1cdf90ac838900ac8ae4b4ed20c50a25e1a04f0008da4d71e22c38600e9e22c01f101c28a0b1b1090e0803b016ef4c298714302583846d92f25492e61a28700f46117037a238e920f862d69e048ddb2002cebc4a8b80416c6010b4)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
