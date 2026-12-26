module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 93 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_445 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 16384, 18432, 8192, 12288, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc41577286bb205aa13bef92c24d0617a84e84b74ecdd1420aa2edc27732199a25b4a5c322e5c4f6a8328d8b766e8f1055ecb1dc99f0683544df3dd613d8a0ca14)
    (by decide +kernel)

theorem part_0_0_446 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 16384, 17408, 12288, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x104b60760cf7444de375aa2dd8882ae817b46eb301951a1a3560760c34443c6a8acbd486d0ab152f854c24fbbe31cd24e9bd120c41237b5019435a441a68868d5831d6dc106f42a363a184c2f6ab3741ad2205ed5683782c588560bdaaf2cc16ef028de85476cb84468958060c66db5b89faac72db8ded0baf417d6c2d46a5fa160dd0f185dce5815bc2a50eb6943c6ac0f42e1348256e346309fbe26ba5b21ed1ba21b22c1c7536636d46f685d96a02427ef96ca2ad6f4f61bda80ca1acd105a6fd150b98f3c5cefed2a91e12c8b40ded406510f642f9f3c5e5da3160bda2776358cddb95693d134297d82f6a072c68ba9d49564b8dc4596d2d1bbc9d343da3106571626349b1b8f121e355c218a1e354843867b2891855ec5252564177dc99670d7a5b4b3a6691bda80cb3555e1b2942ce75de594a2f91bd0177194970d0f1abb51cabbc295443c6175c59b6e105e35590e7182c5bbbb47a84176a64d1d890feaa57a84174373894875f4d9a812be7610da3b3746bc4175d3b67318da957aea814b72b9d436e77780d79b81ab72ae86f6a032c9ee7e6876511ed20dd94ef0dc6878d545dcd5e62ecded105de24e2e9e71677a90888044c42f6d5570bda418ad30e5f1bd07cf151dcbd89551f52f2308aedf305577a7b504186d0c7ac935bf69b5e20baebea8cc42d7192bda20ba1c)
    (by decide +kernel)

theorem part_0_0_447 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 17408, 18432, 12288, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe86a3ceaf04127bacfd6e66bd030cb2072ec617b55f969e06802507d42f68dd8e24449ee40bd4afcac93d434ad02f68dde526c82f1aae3)
    (by decide +kernel)

theorem part_0_0_448 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 18432, 20480, 8192, 16384, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8679747cb31bda1770b160819cf06ba137d7899aa18832b)
    (by decide +kernel)

theorem part_0_0_449 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 24576, 32768, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20673dbc568597d463df2b34e41865e7236c89930b4e57059b4)
    (by decide +kernel)

theorem part_0_0_450 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5f7d134e45794d135885eae952b4e175474bcf526ace175f17641f58aa7995463b4a374972a39fb4da7185d6d69f934e155b9f984e68d18557a6efde91a30aa02abbf1746882ab54d60408911f49d2cd3944ed393c3989a554483e2d7ca74c234e20bb774ab033ad4413da174348bcb4269caafa79834245d502e69db1d2342d86dbf7c16d8af69c2d8bf193b40884cd0ad3aaab153b8590353ab4e41ba193e374da70a608da49ebef6469c8ae97d6600bf8ebcf234c69335e720a549a098605a4)
    (by decide +kernel)

end CompactNopert231

end
