module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 273 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xcae098d50b24ab10db2b8061241452acf368ec1490f174626a8ce84c702c886476cf93251354ab4873568060863df613daa742ea76b9b4e256278c9dc5cbcceba8cb817b356713ad4db35737ae4c2b56713f03c6244)
    (by decide +kernel)

theorem part_2_3_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x65bfa41b91ae2d3bbe76053f2ae046c5627645b4759af220b542769bd7ac42b557bea3062a3ba8be29a03842ed13726f25c0e3a9bb2da938c36c0896eb88738ace276d9dd5fb5cd71485d8eb47927de6ce898ac2ec589cf6c1cb7e70f45b521760e8cd789e483db63eba51c9e2e13fbada918659cb2a8074bdca478c16ad4ec6be16ac2aba7c087fe534b5617a6b8d16d0af9ef2944b5617a498c10)
    (by decide +kernel)

theorem part_2_3_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2e9f560cb272b18334a83a8b4345a2763e1a33f140985c92bb289c73ba97ae6a0037f444cc62fc43c14f6e08438512df4d3d062e6a8c5d6521b3006538368117630db32e4f3b772dd88b946106d6cd31f4d1a20ab21eaf08571b8ebebaeb0d180464f5f1683934131939ba0b273521b5eac31e989ca57853201c1e32dd659b6633bbdcb148832b9831044adeb8f7514caa28b5419617d54dec82259413546766d8d69e6269b06da57d85d788c2d489e163e2d300975676b8512e285d96be55db49891a50ac317c13eba271489587a9839f8bd9c868a42ecd7301bbcc74e940634541744772eb5c236669b551dcca5784c8ad19aab5d649ed5354938836cb5d764c0036431f03c990d82d49dd972acd84c582c9f4ac321454abb033ed985425c14cf934d76a9e4dc6fd84d505f076ccd4d3ee1ed289aa56eb656aba612c353f456719a656a1b228832c8f54134f99e8e24db8ed57d6816a44ec2f5cc321452ac0f6606aafa102d489f1ea334131c0b274760347d69d4e6ec16a44f8f919b672634ef188d3982ec73e169c2b825c82638164c8)
    (by decide +kernel)

theorem part_2_3_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
