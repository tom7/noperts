module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 247 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_108 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x117878a794369d6d46801564f5ff479e23d253250c32f5d199ca9a25844ce4ac7cb1dae715a55ecba291d98a8ef5b34bb7eac64b48e51ccbf443dc6b4ae4945493ca874cea35c83f3c19ac6b8da3f64ca945230db8d1b22725255818ccd65d292454a2974f48bd3ded7c0be05fb8f1eb47cd192d483db13496f35d354848e8b7da4a07979456944b10074b4d47c186dae8f161b2e514966f02339d3d37dbafcc4bca3bbc64b43b2c8f6583311d9ac9283badd5709347f9f9f88c2f6d4f934e2fcf28ad0735ba60f7a83eb241958d1d2a949bab46a45692bb1a2bef281e5caec5a29315d510)
    (by decide +kernel)

theorem part_2_2_109 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c5e1eec8e0246cdd9e8b0c150c0efc2d6f93f80d5c96b4258cd7b928b70a92304a1319879d34898db6bada29291aa829548215148c329c7acb4e268b1d6d3d056b2a4918658846e4aacc677305212e55be4b36cdb0a8b04196dabdbf495200761305c2c50dd6e8cbb134a3233c2fc3c0fe1d302bfb2a8a4e19585ce6cd270aae1c9903d60d14016dd70e6a86df1f9238a92195c3bc5d093c9a3959ae2d5a56a2eb8545230cbf441bed20d4054cc9d2f69508f00a1d94cd9528a432c0f7f01f089b9a9c30012f12b3364d76e7f87ed80ef4b9cff10c10c7719292308352d13b29b2d41d9fdf9b5cf1525d15d1f44107152acf5d5e4d511aad44ed91cae638a977bbe13dcbe511528aed0a73e58bb1d49b5251525f73be91e99c21c54a93ef0b40bce79524d92b33af8acf1a4aa5149e5f4374738a4eaa888)
    (by decide +kernel)

theorem part_2_2_110 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x19ae3bee4b941b753794316acf284c5e1ece1b95c102d5aa13178789320b6f1d2bcc203062d5baba357b9722695501b349ad19356295a88262f0f1f44431451ae2d0ba76eb6a1525516f027ce80c78b56995271fd1dd1da24e2a385f6d3e098ec3c131d87b651a20b4cafbabcadef63d02d49dd6daee6ec786d89c4eb098ec3c131d87b608cd2d8e79431d49800277b6e15ed265583e36701e7a7c66517d8b526106f6e66ecadf8acef43b44aadf62c324c5a274bc505f3b922932b15a2769aacf53a8b6c84aab62713ae3b5a76a34e2559712098ec3c5bdbad96e678b52fbe9938404c5e1e3323133b277b2380c28b56ea098bc3c0b430c83cd244c56777c9b265fc278a55ecb932bb8cf44c46af15f38131b879eeabdf34549ede2932ecf959130c9e406090dcc5fdaf038b52eb284)
    (by decide +kernel)

theorem part_2_2_111 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_2_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
