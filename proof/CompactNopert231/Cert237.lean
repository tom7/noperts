module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 237 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_75 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b9f576abb7e37845cc03559674446673165770effa4303a6b68f59be68ccc51cb00273a3ab3615a39233315d67d6a14e22b65673758d089b4e576566b35db546dc5439a6a466e31657120db03c16e98b8a78b8aec0a7e5832c4cac5df0681695426e91fbad38db31a7171660013831b94cb1d4c37972466e31659f53947eb3e4cb0903534dc57842f8475949c32bdcacfdf44ed8d758738ee4744a374e2ae5df714b372ad7b5cac5f3726f5bbaa10f4aa80f173c62ce2e6987a972774b6fdd510a3718ae86b1ee1a78b302e7ac58b8ce8c5e33995c654347a9f2269caac0143f6955018ae32d2ca76ab6dc1b8c55a36f8197384571d69f6d107557b5c98a1b7d5af28dd2fe13b4aac9364e33fbd8f530c5da8d79461958824da105ed2bd337c84)
    (by decide +kernel)

theorem part_2_2_76 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x32dac8f14ab0171de7ad6166c522d49dd943e661987b9253c5aaca29ce3c1ed5d6bc2655209dce75ea28050672f786ca2939ad99e3343a47d113699bf30ab98063f0efa6a12dcb116a4e51da68d6528348e42c523763c8c984c582c9d68a1e9e0cb269dd90bbd22ee0da72aac262c1651c1eead0cb14aad63aee894960fcecfee99346eb00a1e311551132685d2eaf3456ce6d9244ec098e05928cb941a64355b2d9c3271f71e56c92374b9688d26b514417af806516211bb2499ce903dacd8814eac44c2a6f9abf5da9934e315a5efb668da8e48d715939300c876a8592571f3e78afde30a7d3fa9d191ebf5e8fd86c8e51cae1474131b6b16016fb0bc206d395d6bdf990da55c3cf904c702c8ff2c9dd3c1b4a313d327cea8fd8ee1dee7d2dc0ae99ca29a324e1019d1b55e836955943e5ad390a9c3acd880c36a4aeca1566bf7d4c2d57a25a313b23468f49ab06d28d5926ce62f1c2df48511a5189e9f139c3fb32134aabf78fd99d4cc9d5662cdcd7c018d6ce2bc65935794b8b046686ab1a5c51bae4ee2ab5c8d28d705a32721cc9ea758a09c92be2973232f17b5a8dc555b883c5bcda89cd5c67ce51d5cdee7e0c6e695f1d6cc5e32e0c6d12e00c64131c0b2304)
    (by decide +kernel)

theorem part_2_2_77 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
