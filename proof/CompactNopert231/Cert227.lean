module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 227 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_36 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe789c5f5e96e054c56675d1a4e70ea609141ccec9ae1ab352293aa07060b3472bb2a698ad56318106c789cbd4d38a5d9b7c3149d281e0885059a0be68c0e8a659c5aeaf2b999966d563fc6958546a1866bfa396716ba9b770214fa20879b4aec4a18dd71e6707d4b168d992d3954ae22cda8cbb688084b468be6b6652c5a77628c92e4ac2729c6c714b38b4f2c4987607e3576814b148da89632342f4195a34a4e8d10893a6c30c174532a62f5b3207c99da5748b17a5d613060b230fac8b15aa13060b29bb14b8ed4717a4aebd40641a6714a42e4130a0b23cc82d19cfa6d28cc58bd6d44b18261416502f8e9a8c859b955f7e5895f374cc575a219d329ccb172dd71edce68cd38aa85ce1f19b0d71285d66e5330656ad535115c5025ca99a659263b08e3940ec56e612a6e668bca0c5a5d65c5a50cae04c202c9cbd40d399a7155e82122ce2aa5b914d574b9245c72ba73512f9c0cbaa45346a58bdab958b4b4375b1962d5bae04c282c84613080b2)
    (by decide +kernel)

theorem part_2_2_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_2_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1901b346f6b3cea58bd6d4f09c8e7fce648ad567a12c56940f38130a0b23b01ff410b17abdd16f8ebe717a4ae46b65daf25a71595523ee84b17adc8133813120b20a7b14d2201f45c5c475e95e3a24d0994b6977456052ce2e59ad2f6464f420afbcc880be86a5316545d063b959c9a7072cb6a342b9a9f1ae2d23ae1a737cda868bd548e7f8e618ad56578e958e5f840396575b5a6629e0c0f395d8d960d69aec776964f974d322e07b56595a618c4b68529e6ce04c282c8aab15cd7132aeccf0d258d3cb4f3c0a69c5ab9604c482c8f04631062f0868ac2e435f361d816dd74a685c66752c5ed04a8641b76a9e9e2e6c55d1717b4a0b584c482c91e5dd7ba0c316adc95be704)
    (by decide +kernel)

theorem part_2_2_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x9277bf4835c5067711e2f1c6f58ba12a569e008319197e62b418b2b6d649876a334e2875a6e59131b50b196a01cb3899d7238e08209b84e058ad266a79ab064cc3996274a58fa2f76c9a4b1a5b8162b419d1c113a490d15ab36ba62ce2b4ab5ebc56d40e3342c56a23ab7babdb28af0915a0aec6f718f9113937e4951ef19acceca6b96f620e928162b499c87738162416615352e6689d487be88363ab39966d558e45a2ddd2712a0b1a7073abacde4eececd73018b1719d6ddcc7412d22167073a637d867a367e2b11abdba4a38072bdcd3cb15d7157042cda94489c9616ee0045a01a273a55e00ba583802671818b2b6755b585cc99912b7c2ada019f2e2d1742c01259c5ed3db13ad954cb38a91ad8d4ee22ce2a4cb6884)
    (by decide +kernel)

theorem part_2_2_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
