module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 95 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_458 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f571c318a948d3aa52f51be62d42c2b4e523b01420837d92dc4571ca46a506b402a994322966d553dc7809516b50b07b9d70b17a9dcad6ada21d81019a7a0306f9da729061b6259e7fae0a5ea56bca3760002dc52640033fb98d2e530fae33000aa4d43b1af28c32c9788da55651e45bb08168d50a7bbeb055003be755800de24cb6776ce39d1738dbf4f694620dad44fc05e20bda777a1ed95d020d7450bda5753d12748ad3aa2b71ff07c6d3946ea92148bf200595bc41f6fdc54f4dcac6f49e0b37b9a7aa13eb5d38bc86859b55515c91425ec6abc7515438efa339ded2825877c5559709270efdb76bd5a77b4e104ae7a399171ca464babf5d2f159ded3941284c282d2235c6db403caae7d3999d046458fa360f59654e7185a4a1fb0adeb981ab4335e728658057af6c7a735b7191aad8f3769ca20cab52ee4ccaf6ab9d37135e555c1f2de9b4e55544c04c202d1dfd5550dc939883b3062d5bb99f578cec8544f5d82f6add569a713e6956e32af60810d0f014542ed8bcc50db5373145e555ca5783e1b936bce177767625b42abb5884d789383ce5764a05aded14ad3aa9f164595f4db0595d710098405a3)
    (by decide +kernel)

theorem part_0_0_459 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1e1fe620bdaaead2353d3185cb2b50cdb433325c42ab813714ef8a6e3902e897a7692ec291c7205d5880fe7046d7e63d532a77b42095b9ccf0a285839586a2e88a7373ca17484c282d201a819e83929f99e64856ab18fa351af98e5dd17ace506ae2013080b47a6710c56acef7badd0a3e0c2358eb358e4e6299cae2d1025504e16e7a456655c31e20e2b2aa98098405a3)
    (by decide +kernel)

theorem part_0_0_460 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e7cc77cc478ad4ee242a6c3c9c5272ba6128c0ec8032908aceee6e1e5151d56a779b23c52a9fa3daf3319e3053a9e825ccb8a78a55284)
    (by decide +kernel)

theorem part_0_0_461 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xdbd114bd48fb1aa4e30bb1306d4f966988c2e82b93a8ccccab79845492304cc0467ae648714aacda97b0d430ab98810bea01235799e1fcc2a1aba3124f3c09e40bd2376182638c2a1aa0baff25082a8ac69689c64268033d870bd4375d9d0a30a6dd106f505dcd105468727c32c33714413d4175f29b3c985435429f49cadaa0142560b1d3998966f0730b15501881286a27e17c9311aa131d87899a4e5be00fa0140cc8166b5d383a9d328ac60b66921a5149d56a127a9d453f0acb913138c32e682cba24a86076689e24c06ab839f8501fbea0d6903ae5ec32b39d3286155762cb7b4bbc5ac61b938d4203a38a3413a2b329051c6eb8a1)
    (by decide +kernel)

theorem part_0_0_462 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 20480, 8192, 12288, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2c3dc67105aa3bb7df5396f09e26cea02ea8c17b547965c7d9cda8c2d509de3a435d9b9d235420bb02)
    (by decide +kernel)

end CompactNopert231

end
