module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 266 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x62d416de7d42eb8a155f560f643e20415328add3857135cd074c5e2a629f738ef456b83ccb945230db16871a1b08d3258dd7cc45f4ce75aa2d2c27a2c774bc84ca2b1ca5375b0d28ad26ba774a7b880d15a5068a46ab163e8498ad2836cd636ef0bb23eec4b15a50eb631cb72c1a6515bbef904b977fa10a247cb17ad489537a5092341f56a4096eda326517ae531c68eada8226355945497221b31c8e22ad230e63164ca2375da40f1c5e58e95b201b2c1d5d328a872a2cce238a553a982833c52a96f55c31749ab9f10dbf1a64ca2b1cb33eaf783e6f48a4e374a5f734c8d6c77ff34c86aaf49a646bc92fae8028c392552f93dbfda264356e44919a5d9dea8065975351c92176345996514575588992c6eb8e86e685bea010f5ef16072525d6e1a3b7616d74dbcad47184ca2375f9097ebe5faf3a4801cf039452ece2349a5bf4e76b0bfc6484c86aca710d26a6546f722de9db4e2b4a1c96b8222416995c233fbaae48a9237221b29ea8b72dc3515148dc95be6d0)
    (by decide +kernel)

theorem part_2_3_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1864490720a4957b2fba9a1a0f43454b3a9b262c613c19c1db2b8155169c52f7518c57a936cea56982bf8e9cb259d65a05a65d88f8b90af2bbd8234e159e08cf9fe134e155c96924eabb17823da70befb7ce44)
    (by decide +kernel)

theorem part_2_3_45 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1d1f29d3727300285ab3bbe346cae059ed9a66b504535620cb330da7bb06a8882e9a97c3b6d735c5a27427600e660e2b485d472b834d3e7ea876a82ecd3415b4fac8675f1729e2c5065316c5085ab57a2e287f09ab0ab1d75ed094d385d75341cad6cf48952a385d2935827663eb69a09ed0ba92cfb573b85cd2b5e20bef5c6774bad2a5d8d1152f6aea6882eb497a44e37baa03d3a3b2ab9a9763473ed2e3b5ec5a841d5b470b59c8250554c0e2f0616ad569c8)
    (by decide +kernel)

theorem part_2_3_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x13178797d7f98d420acfd7d45659b6229a257f0f8ce9b02e247ac07516149a97784ce098bc3d1730949a557e4d8bc2ec7457c42ca2d762888880b4697e856ac2634b53714a2d4cbc055a350e669a915095bab7808959f36876af71a07e63c3787549a938ad31a4131787b753a02217b8ca18de2868201cb16a472f48d6e6a38b694314525767195442b39c10d1485d8f7ed4633e6f40b542779cfaed92a18ad60868a82ed5d2281accc903151dd9a576efa10dbb62d2419756f0972e89c3e68b428042a2d49c41d4a8984c761ec956da21951354bb31194ac420ad4bb936d5f4c8d272a131d87a5a4df2e5a67e3461f5192e25e63dfe625e01c528b5250eedcd593d3e857ad03132b2d3a9db5814cd0ab287d853320c4d505d89a098ec3c131d878064c2a3dbafa41f265f5cb0dee2dfa8a8601d3169432c074aa33022fb6a16a4cec4b0da1dec7ca0818ac4ec4dc8)
    (by decide +kernel)

theorem part_2_3_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
