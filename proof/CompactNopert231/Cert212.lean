module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 212 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_231 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe1309878f81d20bdaab2b785a39d2f5f49ee416b0ded48658e3a3666713ec6b5c3b00994b5f5435db8206d4a041b617310a32bde9a16eb3f5d1e845142a9329a918832a747e065c2df39a5ecf4082e8b0e0c546285e356316fc5d3a9ee252b667ccb09a91865476ff4adc3b01c3aeeae37a04d34d19c6f17a5936ba275ae46e1585344169c84e75be710fd78c01bedf6a2de3f67641c8af026b16a0da9d40871eff855684e6c4f198f50c513ba9d176f759606d4a4fa6cc7ccc78c419538977f395b799710513483760745ece47104aa6b352efd4eda9608cd1882eb7328c9a673b34ad3904ea8e2dfc43770d23968622bd2f05fcb194a54d79c41944fbb8d1ff5c817b44eb8826130f3ada71a186c506f491d42f6e70617a526cbe828cadd3435224eabdd365acf135bd3247b8619481e7b8941b44aa4542f989ed563acbd65f8bbd1a3105da710d26be6cd1b5328da9556aae023ce6fdcce2025b8305c536a472b76885949a907e0090e4621646d489d763308336aa4a649512d916e2c33918d9a9921b00fa7068f21627b4a396356ba4185ed5634b5ae8e617b55899)
    (by decide +kernel)

theorem part_2_0_232 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1f1dc417b55b964c9a70aaa7c991da15626a878b3d830bdab753882e3540ad4ac752facd0d02d3aa5479a10bdcaf71e341b4e15545218b64394e05734e17622f877c5b830bdab75a37b6535ba5716b57a8d982d5a852c6dd10b96abb6a9a03f1c1deabb18b202f69dd6a3814b0f59e2a6b8a82ece83236e76ee060b654441772fa3cf2e0d48b8b40ea7a69110f0eafa7184f0ea8b56ec85699b3d830c5ab75ec9179040356ad9b071a1f3bd171681d8f4a29e0d710abeb2eae6b8b55704)
    (by decide +kernel)

theorem part_2_0_233 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
