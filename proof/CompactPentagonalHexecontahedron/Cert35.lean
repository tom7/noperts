module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 35 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_85 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b192b961e)
    (by decide +kernel)

theorem part_0_86 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c3cae58782d874c0cf3bb85b15821e70b62f043dcc52f8666c5757908b9b8362755ccabc10f045f20c1cd8e0fc1d65a8a079b149baa1aee514ec98b0e1803bc445ccd0002cd64079c0ee708a026c706e4e858156b240451aa764808a36422c995ab2796798c878ac93991841ae82a6378d9e97529899162ada7f4138acc3d79669e96236450888b3652b332d6441b9999a2d572800166b5c430737910e643558e9906295aa1eeacdcdb4c80158a549c2b11b4f22e531d97bee2f0086be64d0c887295aa1402d90880166b201839b21166b36d191e707a2950f61f997725a47452dae82e0aa2aeee20059ac8060e6f603cd2b53dad2b05438676800166f203cee647469b943bf2aad0ec457081a29556800166f203cc8d620a630efcaaa356e93f2a1d5201839be80f30a6372e1cb4931a7b98ae1fb1586ad50b97ae40059ad1a41839bf80f3777cc2e82001e094500283c32aa91952002cdf40799c754ac316fcaabaee552706195574e6a15866a51720c1cd698860e6fa03cc4521088816c3e23e479a)
    (by decide +kernel)

theorem part_0_87 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
