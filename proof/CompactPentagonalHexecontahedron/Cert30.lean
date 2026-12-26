module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 30 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 20480, 18432, 20480, 14336, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x22879a2d5e5a49ba38f58fc91755e1a76537032891430b04a8828d9b06af237652c2dcb634f0990da60e48f855413934b80217093b3030600d0b567de571e50dd9a1601e8107a36c9960e4599ad949b5342dd71a51545c5a21a76e5abb1d248d131b6616ecd2d20962d0ce69cbe6f434ec58075a19cdba434ec5ad204f3a8c70626c8d60a01d9a16f460a631a7c98f73164c02b0a54669e26c0c2d1859a2601e98088d1c7943a591ec801d9a16eb45392b0869d8b5a041e6b902571d3bc7e034966c1a762c03d2205f18a8a40059b064638ebef6f7a8b342003d0415d19)
    (by decide +kernel)

theorem part_0_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 20480, 24576, 16384, 20480, 14336, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7f67457ba73042438676934d18ea0c3390e09d05a064f1ad2488ef0854a2ccd3230c0a60010fa86e7476afa541ff75ab84cc2060ac9f3911425311b34c1814aa5f8334c48704b484260dc552f2e92d5795ad6aec0d6e5dab3461e62ce2f933a46a8c78fec30e44486761dcd18c3390eaa9e1860e6c73abd9b144bb86821d50a6660c536c6e81858704ebd4834538c30d0438276209c31208d8f07841a0eb35a8656710c1cd4fa7286dc674f76999aa02e25d786d5a3926b546ac6ec98980b24376518b7dda0476b350070d2a3158589b066186161c13a6c21208d952cb8efe0a8d7a658641ecb7f5034c8c4ad1624f01690904758725300b630025a4aa6274b171ba06161c13b3bedc75b4e693ab5121803a4622264c48200ac719a9b04657f7132d32ae63c1ce7ee136eed3c6752dca05102a35196cd324120b61182fa1422411d0096016c6004b4898)
    (by decide +kernel)

theorem part_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 20480, 24576, 12288, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x877a8810b0cac92174e20059d38c2c6038a001673a30a1b374fc3738401e0b12f02074e3168a703490051842de7702e71b8f63a30802cfc099e72b6e4119f236a2e8a204f3c059458573b2122c1007633a432724cfd340e2430076816f5002cd722b3575342b40154ece2458604f0c24468f92fcedbcbcb3280162413b3880166992a3002cf7204d2139b0eab8c149131477304007ae212021bc462e7edd82b35d18118831e0b554f34c6baa6c5b6b8c440316fb808709e0b9fe1c139e0f3ca5ec6906a430c84885bfd681f5f550889c6b05a396190de0b746e30eabe898b3a5403ff205d132c8416c6020b4)
    (by decide +kernel)

theorem part_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb6328f616)
    (by decide +kernel)

theorem part_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b0f47b0b3bbbda083863710d09ad9d9ea248c1090e19d8bc1042c32b1019a0b62c105a431c3a1b4bb8b11e6050438677d0f620f608ab02c9d8761c915749558658567d89aad09b5cd6bbe6562a6aa1de7d80cac327b4439034f66ac5b7d901093636c313d133ca62a1abaa0eeb4e9e61839b1a894cc9861839b69894c9e8c2060e6a98585f33c3d740e2430076922579260c30b0e09d5db20424d9e0aee8410936012ca3402d8ac80f3f651c40048757d8130d197c148c3002c302771840059ae3614cd05b14012d13202d89c40cf40b62711f13cca)
    (by decide +kernel)

theorem part_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f91e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
