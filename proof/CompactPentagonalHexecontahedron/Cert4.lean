module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 4 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 12288, 16384, 8192, 16384, 12288, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x361dcfa0e2e01c1090cad34eb6dabaa192c1e6bb5a22413b1d2423d698c4870401d591461357155b7a9181332625de2e613d1728bc5b71c76402a2d49ba4cadc5302e1482683b26ebf86e511744e520f36056cee1ef18a14599313298c47f38aa4340b08bd66737b97aef14dae27f1342a8d0664c482b451a56469aa0579951b0b5c268ee89304e96dad1a4f126d4d0604ee1566af4fb3a705d06d9d3736801315e11db7e853f359c93a2f1cb5120b52a1d7b382767b3b0a0898b12ebbdd6bce4901f6aeaed39300e92fd5503129b309b32d511cd38f4e70424e0641b3e84c466136c2ce8055946da588aac28aa00c14d8489626cdd4881e59169919d0402e15806b2e590016739703ce3da772948b30c24382762c545a1090e0803af654c1093625e1ee979d2aa52ed44877656dc73c9238ee554e5878b91b7213334e5c4cbc88212685296a97a4498c544cd6699df010212684e427b3ecd369e2d32604f168975ddce8698c4bc26ab9d0d31896c4d56d14c9369a1f412d8982750049cb4c625300556f4524d79304aa11cce7ccbe40058904eeeff194a329958a0858900f0041738e22411d7244f0cef5c3d165b2b402d207916d234eb4720078b568cca2b9191a)
    (by decide +kernel)

theorem part_0_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 20480, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3bbbc2078e87936a9f0aaba157589968c9c542aa9c390bb768f34162d71e19d7ec3266c9664e2b942ecb8aad9fb253572f51ab9688478695c70755608add1357037a53066348d2bcf26e95a9e5cacc9e1d184e27e46af3da06012b4a534c3073553315cc34f16aa754fbd3e2f2a8cf6cbd2a5069ad612e5093221ad9c430735e28b3ea6227add243d353d17cc6df8c7034b5cf825c9899505b7d843fb28267c12eeaa01839ad486b52153992781bbf05168d106012c28ff57f22f7d6a2d10600ec7b045b2782681839b3441f2716d21179a194121c30276002b83c42411b004f266d37309046c70572843be00dd24d325f8c6c42ac42aa8a9b0c4130e47d2020ba5664bdb8487160c1cd758e65259c706c4f26e85b16042ca8060e6b9a080166cd1172228060e64a826616c4810b44405b0f8819e816c3e23e27985b0ef870b2)
    (by decide +kernel)

theorem part_0_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_12 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b18f8ae1e)
    (by decide +kernel)

theorem part_0_13 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f91e)
    (by decide +kernel)

theorem part_0_14 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x16c76107ad9a3956acc38b0c01f79078f11600f6484ca10a96c1839e0141f4b8a4c41ee27380781978cbcc368843073e481e52bb2c1a70dc70287161803b5852002c3b24011c3867e6d06ca3cee3dc5fe25c33c1cbc0107d8566bf32175ed9192ae31fbc00ee5b4931807ef179d04d169ade22b4c38c1619f8104ca3326c61839f3505c8b816c7040b3)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
