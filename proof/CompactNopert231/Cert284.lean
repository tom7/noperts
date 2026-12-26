module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 284 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_111 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1dc74364435f30090471e717c051215138c3336ef98bf1bed0ed3ddd0a78a82f3599c58a186df312500dce7d74c0bc15218a38832fa89ddf210699c0ac3895eef39b098bc3d1d9f7719b8cd49185d70b8208269a57542a48de73635b2784a185550cc346d1a86159e4dbb0df66a105525e710a8d81599a839db3597f8b553d220ccc027432f4e70617a95502d43873b44eea85ea13ceb7ce9383cc3b6d8f285ea13a66dcbd7194a0817a84ebaab8f34dd54bcce0b2bdaa106528baf2214777a920192bfafddfe47443d8a10652f85a3d0ed85cca85ed13af00c93ea09ec563cc2da105ee13a896d3cf9aea5497aefedb650c417d9d17980e671f9b2c1a5029227d824e6c697b67ef51bcd4c27b12eb010ec3d1b614fe4477adbac369a86175e67b00dc5da817a84eda3d6ea6ea85ea5550e411279321b27bd7abd1ca29bd490dbaaf254cfc619bd2ea8f251eb8378f413d4176710bcd78ece437176205ee13a8b9366fb27a4417645d9f608eb29e585d5e9eb1159f1db02e195c337b9a916a63688)
    (by decide +kernel)

theorem part_2_3_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_113 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_114 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x171d4476812e063533eec3309b4e20baba9a390cb9630285cd13a2729d8db32a4e7691567c95accda722ad17a889a753cae73805b313daaab6b8eb5580c1689567185ba770866f9455cecb8079704a76b8e4106d643524e9ea1b9945134e4773bd92e25aca2de05bb2fd9a720c5286804c2e1e1eb22cf710184d1a5df75b0b9b7171d5a20abf10c26f48d4e8b6d02ad9a4a1961bfd1a664195a313ad3a7944d28d56826270f3a4024989ed53928cf251c1d88dde4352152d834863bbbd339e02f6a4a2b4064c4d31e5b37d69eeb91a512a5055574d5964504d28dcf63e684)
    (by decide +kernel)

theorem part_2_3_115 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26170f39f6ceaacb19149185ae2b3b2b82dbf94a0817a46d74df28abbf26417a46ed5c82f3548abb5c0039b954440b3448c75533cc264bfd4a3033ab5b3da0c005866f6a462d5c14e9512a82b9ca31ac1b39fe1df00485ed48e364bfbb245a61cf54336aa8e6b40c3f1b359cad9a42d7d71a341313879ca556eb96dc70aedddc64d69d3178c327952f6673fa1a86153f2f9d54c5b7ecb1906f485d5a8cba0699854e56d0239700c690ab8577905e955536d01c09890a9ed650e7d9b1018337b522b5c272e89cde1538afb1a2169e34c337b5d4c36fff082f689ce86d5ccf00d4e792eb0514e19b52ea67d205ede58c33495d8d0)
    (by decide +kernel)

end CompactNopert231

end
