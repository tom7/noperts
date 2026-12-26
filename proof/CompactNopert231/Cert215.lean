module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 215 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_240 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2ed02ee497cd0f16b1d365c4d3cd0b21e2d63a6176c26946a93242e98da55484e2a436955715b02330cd2f77cd0b389cd2a38c1534fd4e45133b2ce27316566a3dbc6d640594f38a1d25e89b4ee82d59de1cab3ca0564e2730ed1f133e750f31a066e8fc0dbae0345873147682c666733458aa6b583d4ec7300dab6662bac2998d2aa042652e74d80cd998a395b6886d2058dd0d38b5d7104c4e1e4f269a35e8821e2d2bb8af042f52b1395532d3d979342e434dc5752b6822bf32f9cb31aaf58939993036330e1d3f821a22b039c5a59592aa70831b4aaaca9c5b9b39498e2d41652e29f85b8b6832ce2675f6e0b5981b0e0c308162931472bed18227f15898aa9ff471d8868a152e738d1550714986eb2e9d053174dc943f8c78bcb4d000f8aab716173834c5951fb07ad19201cb332ae71c2772e5383ad18d38a1d256571e8f94e2b2b6b944d98d38b4b2bcb1dbacd99a716ba884622864e49f525b1a2d1ba5c4026170f353cc3c004e20a3207db1d9ec005b5c51b5fda772162bea763e969166d285ae033a3a4bca1d6b411af28dd5d864affc87a066d2bad04c4e1e274e2e750f586d2a9c67587486d5041b4aaa4ce8319990657b46e721f474d638de937a166d3ba84)
    (by decide +kernel)

theorem part_2_0_241 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_242 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e79a6674966c78843e9899967a769cc51cb12c516e30639b0aeb8c66535c9554718318eba28814b389872b7c9b02ad1b32aaa3d213b3aa683954f11311a6d55c45dde31994d711d61ecf027c79fab44062ce261cae65bd22d7cdb3315d5a132ccd7131bf6f0a4a9b501a9770c69c1c595fe59ada81d321584cc575a84901307878f829e48fa799f57b4a375d2a522cdaab711bf26479b44ec46fd9905a3563e4d2c7164bd0ef695d457939be87520da72bad04c2e1e6f2d4c88d0fdb4b4cd79cad78fd62d2dd4c11ed2aa962ecca5c8d18958d9a6b477d1046bce5750811c536e36030da547bb8cab8473ed94d4349a767eaf9ba6c2d46020b25c2b3bc5c53ebc5a730e52d9273b76c668b46ec4ee6bde986b094624a3744d9321b4e9b75ccaaf8260019ee16e661aac2aa002962066555c58bda002c716a4c5b4d2fe1345a37622e004c1e1e5c0d47c4636cca175ddda2acd39a985d4eac2a5d9da928c50f26af3588ff866d2895735b3d79f3702914536a5a69538c7c29c934a357272a26946a9d93ee495a966e5634af95115a34b95b24909844df7d482d614da56bfc4e6d0dfcbe4a6d91cae94f359995c356211a)
    (by decide +kernel)

theorem part_2_1_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 1 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c061e)
    (by decide +kernel)

end CompactNopert231

end
