module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 9 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_20 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b0e9819e777796818e7983142c08076684ba19b9cb324594f9ba8dc00b1405dde09a5464ed65690a9d295b332c767ca8e5a2bdb94af65b843edce557b22df181b63d553c10228db3703c368e40ab10a57aca50b14a9a22c01ab97272678545db94af2b5a43c58a556d6dfc402c4a4a2ab49d8e25ad6d74cc3b729c8f97cbd321f6c5aa9fc18d9a6dce91e54572a8a04c487b968aaa1902a72f51f6dcab6e2d0db4350921989dc85d694ac413cdc72c6dbcb36bca16ec3805f7a95da00554a914518d72b54ed0b8768e4d807630e4a2d58c034622dd49bc26ca9eabb219bf6015e68b764a6151ae8d5571601d4e291a66a69e834898034422dd4f067a00166e10b3d2ee186160403a9b294e2ad3187161803a040f450886490b65038b0c01d8482e31162b98830b0e05d8504c9c202d89c20f3f1a92d86518a160403af885d04df73adec6d525465dae72dd16a497f540208b140653c458034102ce00614102cc44440b61f11f23cc2d877c570f2)
    (by decide +kernel)

theorem part_0_21 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_22 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb631f1616)
    (by decide +kernel)

theorem part_0_23 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b198819e)
    (by decide +kernel)

theorem part_0_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 8192, 12288, 16384, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb638405a27d48d37c166de2b2bacc0cbe1181f47687664d74515b46065d679bf6fa2199705549624738b2caaa8c1a6de3a4c2183831e8f6281f79bedf6a06eeacb222414b2368beb10a22905a2a2aec8e8492c32c182b417263ab9bc168548829603274dcc048ed7029568ad53b1cb9509476d456d088674c8fbd11502aa821d5786794fa0edf83b71c8f743526e71340bda03415664987b4b8c7e1356f19ab2b32bce40db15669172aa9c16bb0f86d15baf8768094468e4cabb281112bc72c285afce19cb432eb34ceee51b8d00dce4eea12d10eae0b43202591e7a32635542c3aae3be35d97a41e250cd0c8774bddb621b157e6854ac168c1dea82ce84fd99926effc239abc49e4aa65fb90ceb3f51d12b865d7a1216cdd956359372157ee4bba568e336d4d3d445046fa9582fd50697876476d222e819cb42aeaea15883392aa97044bc9c9b068ad7020e939678368ac12a7084050424df7b51a1adde0e24841aaf656fc98605288cd7dd8a350cac9aacc8646def2c2b3ca195aa0eece21839a64f0c30735b0b63808594db157b0f8a78f312724644c9c11e1973a548b84f2c2823c32e00899884dfb73107b416bdc8a647d982002cf9222e6132e9090478d1174)
    (by decide +kernel)

theorem part_0_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 12288, 16384, 16384, 20480, 8192, 12288⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1f59af7496349cd0181090e19f77428c39b1edba61641290382750b98e6b4134122ece13651608ae274a9d98c787494178975926c9fa06589199e0c09d53910424d0d2d0bee8cd181417156cf1849e0e1814ab361c53cbcf6384fb8e9c691404bd02ed0fc36c0b11208fea06786d8abd1d21d234a0a8b33cfb2614653ae61c31ed04994)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
