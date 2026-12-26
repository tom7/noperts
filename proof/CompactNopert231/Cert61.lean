module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 61 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_253 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22432, 22464, 16384, 16388, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5cd3bbe9a3cb490c4728f3498ead85e413b9b01d0dac016e17b5558deb0b4b2cf6c93ca634ce7a6ab7904176f24b4db09f2f571d3a4d047882eb4c7d6b8206003d7bb6ad43c820bb062d8987754f23af09645a04f205dd282587306abba49cb5297565b4b0bc827587d2aa23e1c1491a6bd67997904175a54b9ba70866506a64332a5e5e4105d83158cf9d45b86c42609675dc584ac2f209d57eae9870a186baacf2082ee944b398d5dd339383564ab227902ee5cb4e86cdae6ae3a7c9e04f205dcb969d0d9b5cd5c74f93c09e40ba34a92c730d5ae8ce5528ead6d505e413a3688ea71e9c9d1abf6ed5de5cd11e20bb7f9d2ec2e6efb1ce7d0b20c91e20ba2ff3a5d85cddf639cfa1641923c4176ff3a5d85cddf639cfa1641923c417400a37f77c8e4d197ebb6f15ccbc820ba4f14951c695fa7cdeae4b604f205d8a97b97510ad3998bf6c757cbc820bad0556fa22e4e4996ab9b3581fac2aa663c820ba58669ba907d9c124769f78e7753c820bb0eff1d4f61a1e049fc931c826ca0bc8275acb3a7aeef97c5de72388c09e40baa37f77c8e4d197ebb6f15ccbc820babe9d95d5fce54df2472b3cb0ad41bc79041742adf3d72090b55364c0b5ad55a7904174f419a4178d56c4691509a2d4168d3de53bcbc820bb11cc277638357add1bd573a0533417904ec5e9b72b417a6a862d9ae29a214f2082eb)
    (by decide +kernel)

theorem part_0_0_254 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22432, 22464, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2e69dd74cde5a48623947da4c756c2f209d)
    (by decide +kernel)

theorem part_0_0_255 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20048, 20064, 22400, 22464, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19e07447423b35e157383a4688d5af0ab9b01d0dac016e17b55c442f3771af34e31365daf0ab9b01d0dac016e17b557d0c15f2d568c2ab57b72ece24f5fc6f1919249b26595a9af2082ea017b62fa06070c26a15841e24c2fbd43fbee596bc2addc068393392b85ed569450a4d2d3055ad24b0c0bdaaaacbcf7721243b550d90c09d68d54f1e4105dd3212c1cc6a3f754ad8dc0756d956611e20bbda16e2cb974ad77338e27902eb2b1741631561cc4e9d1a023f923c4176070f548e50f17c9316e61d353d08f063c820bb9b01d0dac016e17b55bf9d8da9e3942277aa3c87a44f205dec20aa6f564acaca4d440721501b0bc8275059574cecfe55f6c41e118a9a05a77e3c820ba54ef9aef1b1992417cd9eb1979041763fd2ff43f42aacfa297280974c518a02bceedc75a26bda4106575a0e15ad8d311e25623b5132ffa5ce426adf5692cc91e20bad1)
    (by decide +kernel)

theorem part_0_0_256 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22464, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x62a0629187320113fef7fc6eaf27304714779d2dce2d1f09ed2065)
    (by decide +kernel)

theorem part_0_0_257 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22464, 22528, 16384, 16400, 16368, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3bf181228c4113981d34e439fc459b1ed105d)
    (by decide +kernel)

theorem part_0_0_258 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22464, 22528, 16384, 16400, 16368, 16376, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1c6aaf2617895)
    (by decide +kernel)

end CompactNopert231

end
