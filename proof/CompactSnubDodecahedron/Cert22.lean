module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 22 of 22

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b0f2b8e1e0ec3ae0679dc3b11821e70ec5620783b15881e7ade8895cf157b08baea84fad4339495f30a26930cf137f92d5fc44cef03cd3744319d5612c1dd53195055c45b3007770ec560279c3b17809e4e4f4b7307571c0a9b846c7e843f9495c3b0abba090247b0e4b2509d729e36d8cfde457a02ba7641dba4de43d5ec14dd3d33a5c2f743fb90777a016cb1055fcc7dcf576a625bc5522926e786ea7132dc3b169981e0ec5e207ae52867e4939355f104cfb0a62e5a40b3a4b4495158de6591296bc166b4ec161ec955fa321f7c09fc8c2865c1abcf77b75a6f37e57448e162eb379b28952b6372ee17608a23faf55a790c15df1508d8cfb0715466e770aef2b7409a19dcac581006f4f1f111e9aeeeb22fce6e36462cb769041712b17325f8256fcfae2f364e6cab280b59ec98be159f134576e551aa05521635179c4c754a0da1678051f368d2e8ef6379c65265d19c388058282565195439c68965956083a3d8a6192f344a4ba9b9a762f187250fc5294c59cdcc879214bc3c19d2579aa614f22bb652ddbfdc8ea398f0e7f320eebdf4dda700fd87b2555b7dc53d8245589149e6e3ddec82ed7d08939b3bb934275e58fe40e817372aa4d5caed673b730f191c29130b82c5dc9a2852f5d07d2e74bbceb1cad3a9f14266c01ff177281a14b2b05518f53b4895d19aed8343743afca23b67408e6cb3ddcca6932b7133002a2)
    (by decide +kernel)

theorem part_0_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactSnubDodecahedron

end
