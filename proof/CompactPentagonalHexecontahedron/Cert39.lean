module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 39 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 20480, 24576, 16384, 20480, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xd4748b4b630c24382760886d13f11aec8a184875b3010c3e0fd520424e740b0a416c4fa9890e0803acf240268ea186121c13bdb5292dbea52d286b01c13a54ac26cf48d6e2d89e1c13b8ef94cb4c61ec0604eb56ce6b9d4e6084870cec01dde83bee4c13346b4d21715c75ad9a6f9bd3956b927279704f17a31330f92273192f6ceafa6091890ef4e21764bb3d0d3189461c13d2085cc1fcd74f5b3cac4141090e19e8210f84416c6020b4)
    (by decide +kernel)

theorem part_0_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 20480, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb633103d4020539881e93930814e6f0a4ba5e8aa72f3b2142a104870aec3fda4afc8c3385080955373d4d944af40824385768a41029aa05b1b881e94b8c457b30cccb8779ba0b8fd66e4d5fedd150e9048675451d99a4ca822e255505b9593db896b7077712acb8774c11208d13cac9fcf2ea9822411b023d34f1d083090e09d81f77531620424305753d45159060e1413b0b205d759550376c358422413ac4153b0440ceaabf9e64aba36b31692099ed158bb7494da2ad0da723cafd099220a505eb251695e2755a190a09de2256a57ba50b6982928862ba68442da42259a793a93b084482755a8294dfa104aa805642411ee116811682d8cc08f4)
    (by decide +kernel)

theorem part_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1899391e)
    (by decide +kernel)

theorem part_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb6328ee16)
    (by decide +kernel)

theorem part_0_85 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c3d1dc2ce16c4a64e479dc2d8ac40f406c2a1029ad641f6b3982126b4070b08482352c249a2416c56047a3e42aa1b30f932ca084870ceed7409fd2d4503090e11d9321b40b62c105a2b9ecfd9456c0888956a0b1d65b8c1587eadd45635d392a7347e8488275fd7a20b2d82afd04c1f6a58ab2d5207ac5f05ab565bf56c88b62742355d2ae48ec034cfc8041996fd5e8437632afccaa100c97dc209384aa4643f0acded4973df8975c5d4e6d892e626c4f04ec5288a0d884860a09ded902126a8e19c984717b9cd3183070a11df709b3588307367c7464c1060aaa7116005b138819e8ca)
    (by decide +kernel)

theorem part_0_86 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
