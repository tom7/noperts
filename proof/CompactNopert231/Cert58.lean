module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 58 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_232 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20024, 20032, 22512, 22528, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4a51614c1f732b0b4518df97aecf8702f689dd580f16b5d0070bdaaeac078b5ae80385ed56bc8fbade6ad5d9d628cc0bdaab5457534e6cfaf471b947246923694d1af2082ef5e2b424cb6434720edd1f5217904eb95189e30bc4ab44403ab538da85ed57a442a9bb11b9ca1435b0ed826a6c8f105df2c001b520c714991a9dd89d3447882ee00447129723b05a8eaa75473a23c41761c9267df3b6bb2f3215b3a9585417904eb5a175fb5dd328cbce4711813c8175b13b5ce69f7dd6342c421357902cc2ed7904175806bbab05599209d69b7a27853c820bb19ac5e893659d1d5b7b1e6297904175a0f204c76eaa17915d8a1d57194fb74a5846f4ada967b23c4177a602a9bb919dc9d42db06d9a6b2c8f105d2c2352d4d34cd38abb52bb73aa9e4105d8979dc6b64c1e87619fc2282979041759e833482f1aac40f20470a0fb339c6e010007cfc1b89cebbdc452c53add69cc6cde3106deba45a6d1f26ac58dbb578973447882eb56eb3948374f2e1aa4a61e4105d622)
    (by decide +kernel)

theorem part_0_0_233 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x105d83f1c4af2055bd400050b33c61451bb440b0d417904eb)
    (by decide +kernel)

theorem part_0_0_234 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22464, 22528, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x622179b2005f39211e1558f799ca5db63e2056506bfdb566bb8f2082eae38b6168c5f1accc751a1e4105d2c26a553270f2380d2df13d4bc820ba5c)
    (by decide +kernel)

theorem part_0_0_235 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22528, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3c8131dbaa85e45714461cf0ce8019ffd7fedd599cfa39177865ca8b6b44f69032b)
    (by decide +kernel)

theorem part_0_0_236 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22400, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x404ff3f6d0e094017ad5196d060d40cbda41065)
    (by decide +kernel)

theorem part_0_0_237 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22400, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6ed1cdb4a4d652e9b2d021e25a4b320580bd6deab1d7b4820cb80e6479aac797710a2c0842c1eab544bc820bb7e0ec792e2b09e4553c07323cdeb8f638d0c1d00fcda38c05e413ac8)
    (by decide +kernel)

theorem part_0_0_238 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22336, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e3558f9ca69a1ae6c68e027f0f2082ec)
    (by decide +kernel)

theorem part_0_0_239 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22336, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5bee29e4d658ed998ea343c820bba636469b5639638e9d26813c81742c1dadae24af808b07aad512f2082e9)
    (by decide +kernel)

end CompactNopert231

end
