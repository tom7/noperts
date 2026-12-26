module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 1 of 22

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7631f0e16)
    (by decide +kernel)

theorem part_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xec670196)
    (by decide +kernel)

theorem part_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 16384, 8192, 12288⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3c002e3c39436b7830c3c1bdb3b3a96184d3bc20c47b1db18ca0c2da39edfbb65c384ec2ca2477b6192b44b1724f6b62ac0015ccdb33f1cad9f646b4e6ba4ee0e82c16fb0d4ae92b27df2750755e282261b28fa4962282a6979a5c595caafcc3b67b3525d22a547543d36bcb8b2da95debea43036b260c94eb1332b3e3bd6d2d2eb5acd14ac3ad2842966a05543b59e15d6b6e774896101e96b2650926fe9f55d6385941c517d0471c3a1545d5a5de080ae6f5c9485ab4b8aee6085ab28746d2a15bab2912fa9cbacb8e02db04ea4741d488ddab0ee921d8d00968c3f654745ea20254af4abacedaa9c9977aa93acaeb2af41ad3bcac2870243b86ff1cb65ab95475a2f9ef5ae9546c94c355acb4290670a926d32e79a18954b6a9dd2ccba4b71268dde348a385ba62cf185ce58d756dfaa4c5beb9620bab4bba6536b57004aa91aea8aefb024dc5297144ad4638aeb70b39f6b18f6207b006f446a8e2ba874b1b65682cabac1889b78dd71b814585a5c005319d75826764b68e978400909978e76971651c83291939d2416385a7a0446ca3163acadaa2e1eb1bcd0aef8b50a2728103eb5ead0ae93d38dd5eafbd3f998c78da38775ba2f28da1d5403b1a012d185b8c11884d9b05b3e437ec0baa54c2b0580c6495e4de9215925c400be23f179a304621715b5122b6d5872395f51675d6b58e0af820ec662067a40ec6004b30ec6004b30ec6010b2)
    (by decide +kernel)

theorem part_0_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 12288, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b198981e)
    (by decide +kernel)

theorem part_0_5 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 12288, 12288, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7a1d5b03030515893b3f3033c159bac5ff1b5c1e5158a5c9ef9bf8d0dd6c145860533d07f73fc04897943bd759dc4171d9d251b307cc3debacee1b2a5d2c53d09ed759f0814c240bbc133abbe38faacbdf82ca3d004f23022003a1b79b3892ce5e7199d4f1c478cab7c5d60ac39cde540b6f4cb75461e76875b8088e555f5c1a549b68e850b14035c151270d326be03ab23efaf9099ef9d2f15ed1153ad92c60f2ea813058846511aec1846a060a2d3505c43b18102cd07d0393bae9732137b6bbaba32518a8a1732b4ccc4eaac7536b0e05b05c4e0cab09b6c8abdeb06ecba73255062acebf5785635edaeb012d4d2b6aeb43d00bdb59d703f8639dac9c2cd0c8b40deaec834039f5e8032bdb591b74394dcd1bea55be5d1983b4b718a0657b6ec05676977b743ea8e5780eb45d0b6758449bc4313e058d5e278ca6585eb016cd7370d48a60b2aa00770ec8beea6eadf1e951893b49e1d4cafad602db628be955e987297347030bd47a0fa13910ec6840b345ececc1cd4bd65829da2dac6b314f446f59692bfa2f887c57a27215472bd6803e22f8b0ec6040b2)
    (by decide +kernel)

end CompactSnubDodecahedron

end
