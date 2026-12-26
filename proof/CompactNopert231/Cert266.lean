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
    0x316a0b6f3ea175c50aafab07b21f1020a99456eb1b87b33103df0051f44c00e93dad7ca64b38655a1c686c234c96375f50e7db5ddeb8ab335ecbfcc3221328ac7294dd6c34a2b49ae9dd29ee203456941a291aac58fa1262b4a0db358dbbc2ec8fbb12c56943ad8c72dcb0699456efbe412e5dfe842891f2c5eb52254de94248d07d5a9025bb68c9945eb94c71a3ab6a0898d5651525c886cc72388ab48c398c593288dd76903c717963a56c806cb07574ca2a1ca8e1ae403a264c4fcf4039ecf43c56938e56b69bbe70ae3c780e699264ca271cb33eaf783e6f48a4e374a5f734c8d6c77ff34c86aaf49a646bc92fae8028c392552f93dbfda264355ac4349a5d9dea8065975351c921763458b1099d81f90a54c94375c7437342df50087af78b039292eb70d1dbb0b6ba6de56a38c26511bafb0efb090900c5c120e991c6ece2349a5bf4e76b0bfc6484c86aca710d26a6546f722de9db4e2b4a1c96b8222416995c233fbaae48a9237221b29ea8b72dc3515148dc95be6d0)
    (by decide +kernel)

theorem part_2_3_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xc32248390524abd97dd4d0d07a1a2a59d4d9316309e0ce0ed95c0aa8b4e297ba8c62bd49b6752b4c15fc74e6d6ed736982bb01f172136442d5abc8d9931d25405a5301181aa5e9ea002c56bca002dab38832a6924eabb17823da70befb7ce44)
    (by decide +kernel)

theorem part_2_3_45 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1d1f29d3727300285ab3bbe346cae059ed9a66b504535620cb330da7bb06a8882e9a97c3b6d735c5a27427600e660e2b485d472b834d3e7ea876a82ecd3415b4fac8675f1729e2c5065316c5085ab57a2e287f09ab0ab1d75ed094d385d75341cad6cf48952a385d2935827663eb69a09ed0ba92cfb573b85cd2b5e20bef5c6774bad2a5d8d1152f6aea6882eb497a44e37baa03d3a3b2ab9a9763473ed2e3b5ec5a841d5b470b59c8250554c0e2f0616ad569c8)
    (by decide +kernel)

theorem part_2_3_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x13178797d7f98d420acfd7d45659b6229a257f0f8ce9b02e247ac07516149a97784ce098bc3d1730949a557e4d8bc2ec7457c42ca2d762888880b4697e856ac2634b53714a2d4cbc055a350e669a915095bab7808959f36876af71a07e63c3787549a938ad31a4131787b753a02217b8ca18de2868201cb16a472f48d6e6a38b694314525767195442b39c10d1485d8f7ed4633e6f40b542779cfaed92a18ad60868a82ed5d2281accc903151dd9a576efa10dbb62d2419756f0972e89c3e68b428042a2d49c41d4a8984c761ec956da21951354bb31194ac420ad4bb936d5f4c8d272a131d87a5a4df2e5a67e3461f5192e25e63dfe625e01c528b5250eedcd593d3e857ad03132b2d3a9db5814cd0ab2575d16aa0c4d505f71e89a098ec3c131d878064c2a3dbafa41f265f5cb0dee2dfa8a8601d3169432c074aa33022fb6a16a4cec4b0da1dec7ca0818ac4ec4dc8)
    (by decide +kernel)

theorem part_2_3_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
