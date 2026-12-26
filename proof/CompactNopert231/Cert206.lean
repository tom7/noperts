module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 206 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_207 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2efa131435c0b20a5d18db8d08f0e5ce1303ad6fd86dcc9e2d62862d4c99c2134eab731b6491ea6875d9185544620caef35207f1f89a2ab018f8900b1f080ea8b5620da7474fd105f048d59c2e9e77271ad80c16ad54d3b34cad1d5fdd151185f72e3394bb8ded3dcf4aa8882ff979c593f7be382a5dad93298203ed2958cf734adff54896a84fb4df33366c84d3ab1ba9d09d46e35da40bd6dcacf6a59516ac41b5ee31fdfe029a45ddfe7a6dc9bb19fdd516ac41b444961824dbddd13071bd5be7172b2330e7813d8b506d50f9d3d66f75655abb52367b1420caccf7cad445b42ac688)
    (by decide +kernel)

theorem part_2_0_208 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_209 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_210 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26da48c8ed285d0f151d7a925992671fbee814f17b8c5abb9ce9ad3550f2a6d5940eb0d3602f2e0bc0a58b56eb32751d51f51e92cae055c5ed2cabafcf64ea06fdb019f1695d310b5e64768155d3da9c793264b7cc78b8ae7911a14c45ec6bcc0762340381ab3ba88234b855b0ce1e8d8ace595862622bdaab8835d9c29db95522f315d3d58e6d70b7a162f33ac7176bb254df1595d1f1cc2cf2b82162f4bac9be9a841ed75ceb4e67ed19ad2595c49536b2f6d8f932e70190b3016b5ef6ee8bce62d9c6bbc4cc6ae34c6457e8ac0a58bdc69380ab3199a3dec4a8879c4ca787d68e4d40930a5ca770243c813e6bc68bd67316d4ecfe837c4aa9037556128b59814b17a5d60cba96e0b9982eadc58bd262ca1a77336a61c45da5b814b38bcd2b884)
    (by decide +kernel)

theorem part_2_0_211 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5a218cc6832c5c6740d97dd277020c5744c5749a5551dcf535852c5c675a763c84c459c5eeaa7a64f8955699eb88741e8493ca175968b1996d508593c2eb2618b8deae92164e4bb7d8299855af90926aeaa4de3642c91055705cf8be5296b0290b92a929de2340d2f0aaf72fd7e92f305ca5553c3d81a8a155db2a24c2a2aa4929da215deedea9433495d71b9608a7f5e4619dc82965e50c5ea49adcd3c89e50aa5a51748278cd16aab9634b83a6b48b4c17435533ce6528e7e8209c994c23ce1b1598b2b18259c9983345c2756eb7d10ad1e91718aeb890ce60caa9d252f83167173a72731162f5596276c68858b954c829fc6832c9c67549db891aed660c2651c996574946286d696b3a84fac63b2c1cc85cca8bca195571e22c5ea968d6c4b272a7b53ac908f2df73312baca4964e4ba73ca91649546f0c5b942c94a968928271042ce4ab8518926c9e98926d1f98926a4eb39c2e08d8814094955d0cb70c0bb8a3b92155f19ca1f40b92a99e819282ab688d9cf4a52a82aaaa3e45929504a408d375952d1c75b0619ec929e6df60032aa807728b392921b5a87c989b5b0f3a7a96710ba5f127be90618a92e907841ac221bfaa0c03aa2f4ba5c49fd158162f4aa538a0)
    (by decide +kernel)

end CompactNopert231

end
