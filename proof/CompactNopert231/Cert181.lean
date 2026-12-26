module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 181 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1638995e1b23f851dda69e90ea9b215db349461b7d1eb32c72cf8859b5556e1f4435a82366513ad3163baa429b1e9b454b966d0bab372f650de2d8b51c268cf183b9f3a03066f73122d58d23c6f6d53312ade8de20cd2a97a28dfbcb752c72b4a20bae9610213cc3734b65700eb236018cc34021cf69c82b526e1854792aa2dbb16289ee686524f874af7a8205cd13ac124cf093aab071bc0ae69c82950886cc28a1176446e162f8eb11d09100e27b9a925ab387a1260db555cb2ea27b9a595305182cb27fa334067b08274981345abf455e513da47446a36ee2bd8859b9572dc3588f28ef6fe91f19dca38e174a95591e17ccc9d3376e9b4830da131b87ba419fba77477e571041742f634d79b9e82724aeb4ec5781d17c5671caa80eb3ba6ecf33ea77104ebeec5aa8e65838ae6904e938f0368f54ab593ab343e51dc68fc491c718a50e3910bcb874bcefa3d71abf1374c0f9c91ee18a56efde1749655f36f325bf623da314ab5c6ec7b34f42b4837426a0)
    (by decide +kernel)

theorem part_2_0_113 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_114 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x51f0a66149e2e0984c3cd75b6ddd35449a4a17504c261e51b2dab9fd234ec72754ce512c4dd4653d9be04c552afecc59452ea674aea34ce2ac51b96cfcc92f0aa94cbd938e3019f80e0f35142eb95fcfe61113202aa6955487f0b44cc6075398d2ab71abca446c1bbcbb85e92b5e9f5b6a8628d4794297b360985c3d666b74ad48c96b1aa4d78c98bca19591757fcadeccc623fef18d53b92e53c6c42e5149416a3fc1fc83246abaa0baa65159658d46e799a3aa0669554db4c8c1760211c2bef1ae5dc337a4b2acb81e31debfc8473fe253b5ba6720825731a0fbf99267147b2ecb77765e8b9734c5e30cabe65c24c56aaafe6499c5575d2b1ffd52966e29da1f5ebb439452ea4dbcd18801b9f3dbb35a8e08f8526717b6eeb5a18f420a46ac8de9ab24ce5175d4d80d8be077210302491bae534e44)
    (by decide +kernel)

theorem part_2_0_115 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2fbeab9a6615652146310a6d43add0d2a3e30784b199e9105d893f6631244cc2ab72fc1c0d2aa034d2154da21a0c4d42a57819dc9eb380385213cd6a8e01027b521962575f7abd1330aadcb80c323085eb4babdca236f26305ea554cc2b9f5f1a64b0b4e590d106feada0805a46d3136876016e82056a558752ddf5e96e054ac2075a8cdd02ad98aa792866b4b4c1a704c261eb4dcb71fac42264b0baa2b9b0e36c985691ba9b97a839c30cd2aa61156c20ad2374ce19658a668805a46ec8bdbd0ac2066954261f0f21b30a1eb7efdfaf4038569037d19bca3340ef74911aa05ec53a2b1fd069509589da2148d569cb972e04)
    (by decide +kernel)

theorem part_2_0_116 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
