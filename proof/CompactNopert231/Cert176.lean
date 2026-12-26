module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 176 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_93 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 8192, 16384, 16384, 24576, 12288, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x15e1054dd5d15d50496a6ddaf96e17d7279572025d8462130b879919a8d4e70a5b592d206bcdce5f14d2b62bda024b4ba9ad458df6d5328a5e5672be8bac289945551b56e9d4b0d128adaf06ca36ba98249685535154e755a856ae41de03aec125e4b52032b2ebeaa58a311f2485d6de9562cb466e36725e96821db3ea09449e30cac163a982494854c58d30bcd5a37374102a4ab1e5da38c327aa68fe90ae6617a46ec654c34b8cf11493d2174da1798d3392ad9c1a39881a56d45a16e9da54c9ea186d1d583376c5df5142f48dd0af2c29821a244c9e375c29d6c4b27aa9deaaa2a3163a6e988e193d2eafaea41be4955a670680667f90894327a5d8ce0d3ae4af3b22a64f5bae0e6d898494d2a9b986006bbba00df79319fb7ba9c266f18655f609c34c9eab48b487ccdbbb5126d2205067d0084ce4304ab70bb2adcc3a9aa64a1bae2853d3315e6418e4a03abe2dcda48f540494974b56c4c5591d32b6d88df2d15377c0e4a4825678371cc834bc6174cb083edafc1ae80301e91bad334c73532941132181d6392b71eb582266303adbb54d2a264355a32267f1502d81dc01235628a7da8f4f0725a4aea533ebf9b7ad27a5546d0d5591325aa53b3b8d3aae7940ab90c0eafae149ae4954b7a8e38268036510cf9e132e4918255da98b55b58eb104c992c6e951a)
    (by decide +kernel)

theorem part_2_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c5daf68234e257bb6cda134e513a4c78c714dcd4a7018ed209d5a60be877b188d3aa4e85334e8c60876904eb5dab6134e555af5d007db86c9560969caacac02f6aad2c42e5cdf54139a3771ffba0da712b172ce641b46255b90aede6258f63c780c269caeb981865652dd3fa94e033e072bcf4a72af1b043d995ed3bbf6d8b96139346b0a9b9aacd203166e69a5e6f3984c5e1e61e1c9f95c905cd0ea236d6b4ab200934e2e2cae99c3c4a157c1f152d00cee5a0113838c595b124dd29353548ae898ae831fadbb5d49a1e7af1534e0e2ca31f842620ddcef8b709bd922eefa054736e0cdee7599a4002b2561e995e1a71839a5d5c51e85c222e8d0a37304745d766a2f0cb00e002e2f71cb2b5db6e8303e50c908a56e05049bdf6f100834e2e396d22fd00a7cde0beb38f1406345c72ca027ce0b320cd3895d62bf55aa7792ffae846fdaacb0089c5c62ca4acd10c2eaa0d1113b96b516e59c5c695881711ef96db642c5e675447136ce6569d6e96d9cb6134e55558cbb632eeb962ae398af7b59c16fad8db313949490ae67348fb6f9ce6370c6f3306e9bbb66e2ba2f39655ded9b7dd6ec70b797aea814d38c1c5b7899e70f4718aa818738bcc93345c5751dedb4d1e59af2e665cd1715d0a39504)
    (by decide +kernel)

end CompactNopert231

end
