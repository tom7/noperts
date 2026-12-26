module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 19 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_45 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 12288, 16384, 20480, 24576, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1272e766119855c7e1c2da8040a78405a0e8ec2a836bd054a8205d04ead9792cad466ed0cc9514ee1ab645e1755055b9465d5edbcd573dc4c8b3580db1e29d1322f210ea4c0db863dd0bcca53463b63c501740e22809a15d58471bf746550d4aca19908a8c97975333604ab98ccee6a047e6551393ee86860225e5090581b74095fea764e09b2e11dbb24ed4a917a1b8a5c53acf0eb8f0d256256d2198ac028497846acecb23b6353315d3074c1384a5f421f240b6d81976c2e6eb6051983ee26616598412a140ca3524878edaf813a131982e823b22733d2070d81969c91b6c4624b04764121fc16064885b67cb021d885b918413605df0eb6da99932914cc174c1d80a0b638405a3d446d1a06a806b300aec7272a2e864c3d8b05c7d03e31ddbe682263b7b0598415605f8f02e8ae4d14d183156ac9f4699362c07ab2c1b141603d5ea958954102a8918d7782cd73756e982b0b859785875f871d965d78b5988f7e1103e950ee5900d2af5cd1479c0062c09ba116a3)
    (by decide +kernel)

theorem part_0_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 12288, 16384, 16384, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3a42809e77c34cf0ff5860470a57a68c08a3fc09e1bb65008a3d9449ea35fdbdd008b14be6d895c14)
    (by decide +kernel)

theorem part_0_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 8192, 12288, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b19841e0b630405b4fce6ec4ce280458a00e85b19841e40753147d16f4152a1b9772b96f9a93c7f4bab656543822c54abaf2a4a2b9f49a2938e0c684cc49db6690441b72e519096dd283dc3caca870557ff780ceacebd4f4987c3826dd52ef8f5d6e65c92a08b14e936cc33bea2f62bc6152a0b074e9c5c262499de1e9f1da1a29e0ca860404ae07c6c862373aac5b565646a72559aaa7833a50a0202db9e89cca3a5f9140c1602dd5605b995a0062295e5d3d6b0657a0087040bb5a17ad5b8d34010e09b77b7dd201045aacc62e9f988c7c382b3910d8d40c581c2b952dab011e2c53d70c9a1f051c)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
