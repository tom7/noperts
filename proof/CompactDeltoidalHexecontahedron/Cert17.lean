module

public import CompactDeltoidalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 17 of 25

Written by `search/compact/write-lean.cc`.
-/

namespace CompactDeltoidalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf42d1c00b0b3bbbda09854cc4200509ac268ed5c573d4e632b930bbbdc25da32400107a20f44800082d1e01b5b2ade7a5556d8d877884cfd947930abadc936dca6bf9232a950566601c561754295e5de0b4e6df1cb60e55fb9937e69a88be3b04c1c63b799d0b38dfe9ec8c55255a83a626550e60b5628c03d89e8cfff7aa44061392696b461163f533bc2f26153a5917255835a89b75c4ed127814eb585dd6792ac1ae2d7935da36dd18b1670d56985dd513155833a00804c98aac19d00803c09d69c35a59e8d48c2ae7a5500205f388101e87c400033d03d0f8004079de72535d691e489594b6ef689768ce00101e81e89000025a3f0734258ab39006d849d01e89000025a2c9a489366757e4600c2d980f44000012d0a61e87c4700313cca)
    (by decide +kernel)

theorem part_0_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xf4562380191e)
    (by decide +kernel)

theorem part_0_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 ⟨16384, 24576, 16384, 24576, 16384, 20480, 8192, 12288, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1e868d26cd64801023534926cdf480203e1702ca83def3449b61575b000204ec1924d9bf80020462846be7c4aca859d8aff2700181f0583300100f1a2ea8777400811809e162b24d9ae62ea00609dec2a6c39fa0080f80bd9d949ac104007c2f67652737981081700e66d5a5652284eae673ce5a62c2e0a2de0c00815814dc3265132dcca2d2f30ec0636a469213ec13378f19da70dc2d7b218cd0121349716dbb67652f3695bec2a6c39bc0080f8493837b337c0080b651132f06c3b544343c5bd6e9d7d004e7652f252b0000400dd207901a318be5add26ef67652f33e04009c2703e9f358ed6da0b059aa2bdd7ef00607c2c21423608507a2f00080f377a760892cdb579000408d2834459b39675c720d5d84b379b7480e0b691ced00407d4804f61fdcb259bca914527b33643e07977a2a6257b3c2177a00081b38e8e03735024e680cf67842ea28b87a2f00100f08aae03735024e680cf67842efe0004118b)
    (by decide +kernel)

end CompactDeltoidalHexecontahedron

end
