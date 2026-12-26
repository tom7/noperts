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
    0x130987a2e91d90413da8ffb18e8bc7d60e7f098134e8f4d799865c6da087685584d7037414a40d61664369ced8b05ee69c56c72309da6c341825d399dcd33a8f0296563b953680b4e8f4bb9881da6a8d55927ab20bda269c5b36a3233ae93f742f66946275c27351992b344a1cbd51c305ee68a581dd482d3aa9c8ac19da6a64ed64d596cedc0c959ab39a728a546bd08ed2aaa34e004c261e6768c82d1a4f573b27369cd78c268d54826130f3162fb98da54992f9372130d879e69564e40b469be5cde6d10da54dc2e88261b0f30e653995a34dd1b26e440a5948ad3a3fb7cfde457aae28049022549ac69b9a79626c0d50761a869b4aeb30433b4d85bb9f5a2de472d9db731615b389cc5b5c5fcce134a34bd4fa4d88130cde2869b4eec3d1b419a6d55e7ccf82ccab4e356201309878e1596ac82692c53b4a375390983c3cf7c9c29eff244c5a767818ca04c2e1eb31c33535872166d3b5c97c86c67695fd734130b87a2f938b33456879352d70119411a)
    (by decide +kernel)

theorem part_2_3_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x158f6a9983234e56bc48cdb1516bc14d0fb57b2a7734c49607e3012829761534da775b4bd66372b192f5b5029dcd20e583e876436f82166d3bae2ce6d2d84d3944e3b5f5d7a7b426946273eae0c8f562ace3a9eeb284f80c77348294f91585da69bdced22a7d4f320da732acefa49ee6ddc8369c8eb39ed911b14561cfb2e52c404847c0391cd38c56877e84369d56a20130b8791f1b54c6d2aa95791a6a856e16e13815a9394717739d1629f53042b86a775190cb374a41b4aa3f362ce7d10da553d5b3985395b83afa2bf61b52573c2ce704)
    (by decide +kernel)

theorem part_2_3_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbafb23b4297c5f3ad0a3989ed55ae91187d5a9200e467cde44ee80405ab51e2f6d5e610bb06205b74946d385b70e341b9d3b42cd7ece2b8267da9bb5ee10652dc8b5060a46634315d9970581dcd388328748ed35daafb3f9cdae389d8dc1ccb77b9ca9c5734e17534632523ef150e720816a8e293812b423857e72b403bb8c9605f402c6fb53b5eb508363000dc661844f6a9fd73739aa830a84acc55ac14f304d5df50285ed50a572af23c4b2d2d65f6bca17b542962dc5290669c8d7882eb39a6e244774b70285ed5baa6b3320da712a80126ba40a16894e3738809a6b64a6db4b8db76c80cd7104e98d9cec91bf9e502fb30ae69c419553b68893b3ca050b9a775716b6186f7d5f5239a77594d00985c3ce54cb9d4a616a86d759f6aac66988d1852f0a3350679c4108d1a6e74653e5f631b489721f16dd9bdc5f37a34a30ba9a0989c3d27c3865a8fb40cded73a8cecd681936850cdaaeba8c03d26c62da8e46a684035d9b93966d48c36700568b6d606ae655a20a9cce72874cdde8568d471231c57819c1aaea818d5a56cca30cac57990da554a684)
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
