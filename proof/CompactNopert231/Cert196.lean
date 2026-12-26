module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 196 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_174 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe986f286a1dc454e7c37a64234eac23c7160ca990cd61dd4e1b1a8cc8d3aad4baef2b44e3e60f6c2ce8b84b2ab5259b4e495495e418a4d56946afc9324d28d55081b5343ea369556d47550d666d3946ec6d4cb1b46155c5d897b394f5a34e51ba98a6d30dc3d8de5a9e5b5a3126e39a53dfa1d3605e6cdb3c9534e0e2ca826101645a7ad39b4ac873c224d99f301c7069b4e4959c5b9c1ad1967073b15eca22cd8ab5189da6a45497a40995ed3ba9ce2320c2d3ab0353746269d56d271ce0caf6ab54f230221da555a85ddcf477d2ac2d66053b4a47563772c5bf1d3917315cd33b1f74915a755a58336c78cf6c3380c76948ec82b87631b4aac3ac0536955596e7c46d28d58c10a868bc5570068c2e64e2775927aba6b41a70734b6b9c19da6b098705924e42d1967056157e341966955a8c4ed36278943282fce956946175a4e4ae1966d55424b80eaeaf65cb4cefd2c59af285d4e8ddc2a07de2d42f695a06d3bc55a6ccf17ab11f2d04d385581518bb116d0ab27989cdc8d6028e12625a49d5cf07349284c202cba9ad869fd69525eb15ab0bb132eeed0423faa05a755a6e4b4caf6aab6a85d903ad8878c1eecc39f082d3abafa72a6169d58e1c2b09a3304239a775c4869d46d1087734aec4dc1244)
    (by decide +kernel)

theorem part_2_0_175 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x76b2c67c57372ca17410d3b48c9d88171c8eb1517beb27e022ae3948ea617e7bd8211c65715e6f412af67188900f9c0f766cee6962e2ab026101649d1e80d1ec3b2a9c32e2e0ba6d1d30defb18c5e934a77b42095b34e2efc2188e3940eaa5a097670324d0c99bb8e503ad3cac083f41e94ca58bdcea70bbbafc29a62afc23b96454e75e8cc8e3aaee4ec03458d5bcbdde1cc6ad2010e818a49537077b57647803f8fc45b402373460e2ca130e0b2712d80368cc4a7a05d72c1c66e452b4466da6708ee285d88e6a330b4eab2a68a528d38156ea1eb3d875eed5d83226f9b99d43a069ae2da3af4a2bdcd386d4e49cae353ba4858bdcea849702ba7c20c56ad2f48ac55bcc412c6ef62a8ab8bda105a0866b56d68f403ca1753cead08315aae53e145eb55c849e3635c40aa6465b3cadc02163c049c8bbc4c0b2381ed59436d50cc458bd54f9b6425c42a972ec7d0c430a7248fac5eb2865704)
    (by decide +kernel)

theorem part_2_0_176 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
