module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 11 of 22

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xec3ae0679c3b129981e7770ec5e027b752d24f41559e50a6e5c3c9c8d356640ba4e604d9a3d3dbb1533b1661258ec05be93c92ee2c5124896e9ab140996a007ce4487d23b8509dce2d5a4ed34ec8c576fe13b8e790555cae111cb3a47205a491bb492d0ed273704ac51cb2892a05246acf026bcc6eddd0fdd2567206c9461d8b10165183821729bcb05f3acdc5b1c22b96c94cb139996644a4646a48552ef43c3978016d878182571fb4b206ab0ec5e027be4926f496dd5f813b495f105b4e38bd9f7208aa9f00c7461f462bd8060f8209d18aae838793137315a86ab58dd3337d0e7546a40b93433051deaa7f71a4edfc1a5ba47aaa280f6b540bbb156108e8a2c66588e8e95dcc2c30a54fc80059989682150f73c474dfd668f71035514dabf9ee184ac5043f6fdf69091dc1541b8f4c7ddc13b9abc9461591ab9bd9b7882eec35d6bf7cb4f1136466bacb9438e382c09adc69813b94378a66dd62bf6466dc6fb48db8d4e36f32480ca703f5a5098e9bdc96f8ba33490a552a6218745a160c50b5923770ce6ccbde63c25d36bba47baab1b337722e59352b05ad85bad481d8bc20f746bb65081eba2b240983b17841e4f403b49491352a97b9e63a1d8bc20f26e367309be14562efa9e1bb709b52d106177b86ea4d1bf9f6386aa9396443ec757a213289821981d877c5b0f2)
    (by decide +kernel)

theorem part_0_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b1988f89e)
    (by decide +kernel)

theorem part_0_36 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 20480, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b1b8819e)
    (by decide +kernel)

theorem part_0_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 20480, 16384, 24576, 8192, 12288, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xec6e4079acb68dcdf028a74c95f91ebde1e2fc910c095a5a07877afde050f2bd47dcc0b840758ca080de8ade605d02e65382037b6b7e03c887637203ce1feaddfd8efc9b01d5c89fb90ab6f72c2c0657a8e86a1d81e5cd8a0195eb3b8c25f4c697b017aca8985f9f35ab9a0f7b6b3b4dca5dc58ab36a2a0aa0da78aa0042d369e2c27b230d7a9b726b940272eef6d106d81a73ac101bdb541861b751b201f1fba0b7b6ac6c7c44c11adaad829763c66f2bd606508a41f49ec280cde43acc205d29b4e18228dacbb88176e96a57b61ab058d76222b43d3a5a37b65503375026c59206347ba96e042793585bcaa5442e84ea726dd4b2a2f6f38cd66d756c335a21a3669d66c05608392391a8ccd123546b40472309ba8d10a683b1a012d1e27c5d04472bd6f13f42f83b1a012d1a)
    (by decide +kernel)

end CompactSnubDodecahedron

end
