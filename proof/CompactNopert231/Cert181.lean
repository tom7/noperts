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

theorem part_2_0_111 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xb1c4caf0d91fc28eed34f48754d90aed9a4a30dbe8f59963967c42cdaaab70fa21ad411b3289d698b1dd5214d8f4da2a5cb3685d59b97b286f16c5a8e134678c1dcf9d018337b98916ac691e37b6a998956f4d61266254bd146fde5ba96395a5105d74b08109e61b9a5b2b807591b00c661a010e7b4e415a9370c2a3c95516dd8b144f73432927c3a57bd4102e689d609267849d55838de05734e414a84436614508bb22370b17c7588e84880713dcd492d59c3d09306daaae597513dcd2ca9828c16593fd19a033d8413a4c09a2d5fa2af289ed23a2351b7715ec42cdcab96b5a1e0bd7d52afab7744be7f25a2cf9f5e644c421d3694620ea131b87b396c27144abb4c3e2a4246e42ab7d350bd513bd23ba6f20836c4ec5781d17c5671caa80eb3ba6ecf33ea77104ebeec5aa8e65838ae6904e938f0368f54ab593ab343e51dc68fc491c718a50e3910bcb874bcefa3d71abf1374c0f9c91ee18a56efde1749655f36f325bf623da314ab5c6ec7b34f42b4837426a0)
    (by decide +kernel)

theorem part_2_0_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_113 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x28f85330a4f9704c261e6badb6ee9aa24d250ba826130f2b6e6db577d8e32aaae66326728962685394f66f813154abfb316514ba99d2ba8d338ab146e58f2f64e690aa94cbd938e3019f80e0f35142eb95fcfe61113202aa6955487f0b44cc6075398d2ab71abca446c1bbcbb85e92b5e9f5b6a8628d4794297b360985c3d666b74ad48c96b1aa4d78c98bca19591757fcadeccc623fef18d53b92e53c6c42e5149416a3fc1fc83246abaa0baa65159658d46e799a3aa0669554db4c8c1760211c2bef1ae5dc337a4b2acb81e31debfc8473fe253b5ba6720825731a1ac3d705a262f572dddd97a2e5cd3178c32af99709315aaabf99267156c265bdadde017664ee562de5d3158c12a4dbcd18801b9f3dbb35a8e08f8526717b6eeb5a18f420a46ac8de9ab24ce5175d4d80d8be077210302491bae534e44)
    (by decide +kernel)

theorem part_2_0_114 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x17df55cd330aaf4af1cc40f35228a6d4ba8799caa4f7740bd027624fd98c491330aadcbf07034aa80d34855878ca736a44a95e067727ace00e1484f35aa380409ed4865895d7deaf44cc2ab72e036ef6c5c76410335a9d5ee511b793182f52aa6615cfaf8d32585a72c868837f56d0402d236989b43b00b74102b52ac3a96efaf4b702a56103ad466e8156cc553c94335a5a60d3826130f5a6e5b8fd621132585d515cd871b64c2b48dd4dcbd41ce18669556e70d000652d803be4420091ad406fa68d0261f0f3d13c419a55cd9203955376d366ca9242eb8d4e415a55513340ef74911aa05ec53a2b1fd069509589da2148d569cb972e04)
    (by decide +kernel)

theorem part_2_0_115 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
