module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 12 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 8192, 12288, 16384, 24576, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b18202dc6cca2a2a8dd715f7d21534029cbba63b202c3365c784b6ea3de5320c0c3825dda2786a6900a94db18261ac8c50586e78704d970806d81c119b5d7b9661399ad3e81f526a6fa726c10dc36015d965ecb6e6a2330826d5c598ecc9af7a1b7ec013b36d6bd7d5b7b3629b4da25381a0a79e4dc160a854a19ef189a02a52f0cdab5d0311ab7c59e29b865c53a23d8b9ea89a1d7ca385e5cb718c898a58437ec4dcb30f9d26e71a685e0bf36ea12565203c75209b2e01d1290addb89836ef491d96ec6ebbf545e595ad12dfce252a8ce094938b750047d2aa1b1363e604448c9beb89039a2c684f6b9b0b6cf3c18a6cb9596a79c6849a57a055504d8b746163130d3b204eaa9fab36ecff276a7102510b460add5202949324bba8ce9b3073a2bd7ccaabbf72845db1db3e9925d35cd0190d786a9e9e22e4cb645eba346d5255961013b90f12da17ac114970ca8cb58f2eabf560a56d3ca93036155a9871c3e1560ccdaa554886206ba05f21b419664bbb67b9bc8a2182a952c05b18042cbe8b4236fc22ae902d66fcd8254c48675810936b678cc90e7c956c4f26e876a759a910aa12a9616c6010b20b63008596a53e560482581113492c54a34c5311eb1d1245d74efd266e1b05a704898fd22243e1b15831132b94a42c98f5a708b830b630085a05b198861e4b5440849c0089a3)
    (by decide +kernel)

theorem part_0_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 20480, 24576, 12288, 16384, 16384, 24576, 8192, 12288⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x8660478b11208e7047be61caa344c1090e19d6fe9cc10938da31e4d86f2860e737b0a74)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
