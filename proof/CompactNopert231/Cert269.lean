module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 269 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 0, 8192, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130987a2e91d90413da8ffb18e8bc7d60e7f098134e8f4d799865c6da087685584d7037414a40d61664369ced8b05ee69c56c72309da6c341825d399dcd33a9e791d6f7520877348cf491881da6a8d55927ab20bda269c5b36a3233ae93f742f66946275c27351992b344a1cbd51c305ee68a581dd482d3aa9c8ac19da6a64ed64d596cedc0c959ab39a728a546bd08ed2aaa34e004c261e6768c82d1a4f57343773d8bd4106d285d4826130f3162fb98da54992f9372130d87ad8f4268c29b299bcda21b4a9b85d104c361e61cca732b469ba364dc882b17346569d1f6233f7915eab8a0124089526b1a6e69e589b03541d86a1a6d2bacc10ced361d8b660561f7ce5db5ef84f1db389cb2b8bf99c2694697a9f49b102619bc50d369dd87a368334daabcf99f0599569c6ac4026130f1c2b2d5904d258a76946ea721307879ef93853dfe4898b4ecf031940985c3d663866a6b0e42cda76b92f90d8ced2b89b34130b87a2f938b33456879352d70119411a)
    (by decide +kernel)

theorem part_2_3_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x158f6a9983234e56bc48cdb1516bc14d0fb57b2a7734c49607e3012829761534da775b4bd66372b192f5b5029dcd20e583e876436f82166d3bae2ce6d2d84d3944e3b5f5d7a7b426946273eae0c8f562ace3a9eeb284f80c77348294f91585da69bdced22a7d4f320da732acefa49ee6ddc8369c8eb39ed911b14561cfb2e52c404847c0391cd38c56877e84369d56a20130b8791f1b54c6d2aa95791a6a856e16e13815a9394717739d1629f53042b86a775190cb374a41b4aa3f362ce7d10da553d5b3985395b83afa2bf61b52573c2ce704)
    (by decide +kernel)

theorem part_2_3_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2ebec8ed0a5f17ceb428e627b556ba4461f56a4803919f37913ba01016ad478bdb579842ec18816dd251b4e16dc38d06e74ed0b35fb38ae099f6a6ed7b84194b722d41829198d0c57665c1607734e20ca1d23b4d76abecfe736b8e276370732ddee72a715cd385d4d18c948fbc5439c8205aa38a4e04ad08e15f9cad00eee325817d00b1bed4ed7ad420d8c00371986113daa7f5cdce6aa0c2a12b3156b053cc13577d40a17b54295cabc8f12cb4b597daf285ed50a58b714a419a7235e20bace69b8911dd2dc0a17b56ea9accc8369c4aa0049ae90285a2538dce20269ad929b6d2e36ddb20335c413a63673b246fe7940becc2b9a7106554eda224ecf28142e69dd5c5ad861bdf57d48e69dd6534026170f39532e752985aa1b5d67daab19a6234614bc28cff8f1270829b63653e5f631b489721f16dd9bdc5f37a34a30ba9a0989c3d27c3865a8fb40cded73a8cecd681936850cdaaeba8c03d26c62da8e46a684035d9b93966d48c36700568b6d606ae655a20a9cce736eec620f9bd1a5105c61231c57819c1aaea818d5a56cca30cac57990da554a684)
    (by decide +kernel)

theorem part_2_3_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_3_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
