module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 11 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 14336, 16384, 8192, 12288, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xbbdf58272e36878e2e9a6757a210382d2095b6aa00c7152ae0301c15d1229c9ea21f67a99d4c18812be8d0e0716955c2f61c18a75698f5ae2b74d18a189d71c398a3c1a430fa93a2c1078314e9)
    (by decide +kernel)

theorem part_0_0_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 14336, 15360, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x475d9640563ac0334f3941b3bcd281865332b02f51321aa1cef686485dee587410b700d6359d52983c0e4b52016bafd9b529b94ba755d3178fa52b181d7bf4f4c6348157b54e379b51b16ab3473609c21ef44ac6176cacb5055a0ee37acc0c27476b4dbbb2ca40d6a48416b848d8c9c726aec94b670b16974c)
    (by decide +kernel)

theorem part_0_0_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 16384, 24576, 15360, 16384, 12288, 14336, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1802f47fd3d063949e97511392f5435205a462960bb7500896b9854c0607602d1cef184e9391f047162bd6b0a39d2c58c40b61)
    (by decide +kernel)

theorem part_0_0_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 16384, 20480, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6a34619e8048d5b109c35332d26d88cb48c0e88063a0897b75f6a8744d0080704d691cb0070c8f29347a34cb53c804d2377261754c6902a6030923365b6ef59b36982196c7a73aa19ddc6dd078fc419992f8f77ce014918836c20919aa1281106a8db9a054cc01a491ad4075e6178435815065f136f93ca8123568e63c98402c6af49bc4058d525de42d018d21556189a3aac1c900b50dd8029c76a7f69b6449178c3cc960e91653c634656c50c40b4b)
    (by decide +kernel)

theorem part_0_0_36 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 20480, 24576, 15360, 16384, 14336, 15360, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6ac22986598c34815)
    (by decide +kernel)

theorem part_0_0_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 20480, 22528, 15360, 16384, 15360, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f12e39bb0b9f4bd97bb18092b8e64f06d76d82647499ad4305b0008518b35f3238124934854bb274fc32905699a86097ee5c79394e69181d6d2141986532f385c99919b5666d98b9b12359eba1d04d491ca1e74d290dee2e3fa828d2db6246aaf241352472990145b99b02b4a2d9873481d53688fd0c6902ae0142da69cdaa5fa41d3f1561c735a412a)
    (by decide +kernel)

theorem part_0_0_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15360, 16384, 15360, 15872, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf70fb707f43cddab98d958327deec13691ad639290095b6f188c95e4518075d97039290ea)
    (by decide +kernel)

theorem part_0_0_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15360, 15872, 15872, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4000d11ab87c63f3209d0008703f26000c979ee6267240e5)
    (by decide +kernel)

theorem part_0_0_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15872, 16384, 15872, 16128, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4000cfbac4c512e8118282129643e5e79217883e226a18258271de9e551a40a9800c2a8b3eb7ed0420fc102570037334b7ed06e06d0e7252016a)
    (by decide +kernel)

theorem part_0_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15872, 16128, 16128, 16384, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10f524e487336d47542a9230ae8734a1d)
    (by decide +kernel)

end CompactNopert231

end
