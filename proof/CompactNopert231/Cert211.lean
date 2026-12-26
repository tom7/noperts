module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 211 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_226 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x323f5937b42a9e3ab5274985ed5bb0715d60c2f4aa76cf58617a956c9e77d25282056a13b214a5faab0617c172ceabda510653598845f096a09ed0bb15d880ad476595e055a90182f6ac52a51adc6f042714ad7882e8899ced5471a9bda20baaf53936ea83066d54b9ec0aa39dcd02f69dd453d812754e3c77d3e6bf62bda714abdf2c00c2d66590184f685d23e6d9a5a1c1af9c4bfc143352fe796dd527870d59db1f44b781620b7b9e000d23dcd3883aa8d1cdca417a551d0c96eef67a05ed13a826270f153985e6b3e18d95d353c6cd85b511b1abb74372e480bdab50ad2e84da157527db15e0513d8a0ca624519feb2662235e20bade99905a7557582759a40a33ddb34e413ad213fef2155b11ed105d29c0eb09d2616ad2eeb88a42cbd8cda75a0ae2c91df5d0547035fcae66b2d082d5aa9f2b4a43b52f8a2a18a8eeea7958e8878b5551a27615a6609f649b18022df78b55b656f6a832d55a500640b5ac477fdaafb6f7af14f0c4ca2c2010b8b542083581313879cf9c42815ae6049adb707481e0255cd20002975aee002d4d58820b5a986ddb9f9ad422eca354cd1c4d5a832a4c0b5b34e7104534e173964e8fa547674cfe7c7059ab389d4c4)
    (by decide +kernel)

theorem part_2_0_227 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_228 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x70984c3ce3414c46ec74534e16996f933ceb55e8d3855574b7585a2e0149a58c939038615a526a3e731d006f5ca16ad54cb84c361e6e3e02eb52982d5a6e427259c73830ad2ab1af93c30bdaac355e416ad5688)
    (by decide +kernel)

theorem part_2_0_229 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3bb84c3e1e2eccc82d1aad39ad95bdeb342bda20bb0d2d244aff58816a44ebe1271618bb91ed409dde9fc4bd1e20a7d9744a8ef8eb177225ed13aa363b7358fb724018f0d9e2c5024381358a0c7f52bcb576b690e6ae465184d505d4714e70627b13fd6ce224fb753bfe7235c413ae4eb2340263bd1b6a2ee6904e88d865a9d1df4595a4189d6ac7634c7a9960289ed0ba9a03387234e25544daed9536b2d44bc626fa4f8d3dcce8413caabd1f650e8268d55b1ed4368c2ac0a4ee0f04f294a36a44eb13d16cc2ac68b8c42f6ab137049)
    (by decide +kernel)

end CompactNopert231

end
