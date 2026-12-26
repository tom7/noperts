module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 10 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨10240, 12288, 16384, 24576, 12288, 16384, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x15b384a727a913282dd32e6c9315aa8b25ec5fba27f8b86e86c6012e8cb946091da7d5ab2678ad52d3b3725c80aa4cd904d53b3e0ab9400e945ec65a8330496a75a6ad7b555261755490377551fcce4f42a8932a4ff731389da32a481ba1c6ecc616a2dd651c94875dd1284a40d56455361b7aa1265d59ce380496a760005a96a97b9a9dd3f539aa263ede3161b2aa267ab55348c12cb387068dc04f4b25206ea80031c680f50173871d9bc0c3a7d1b072b26d54c54d2304b36307c6048d56744ba21a80abb8650c34286aacf831835206ab8b4b894302adb5b52b2f545f2e7f4a2615f4a20d449f295248c1286dabb7ae04d46941248dd6f4bc97202a19b1ef4d7202a4262919aa18da3ab2b40119be6a33bcda2b1864c72b9306096ae34157402c6aed4261bf3a20b91b95ad45b446dda56303bcd13ea36e18564d180b48dd66348c683540088119e7cd9085828d3c4946336bdc9d2e0918257202426a6aa610755239baa1bdd7048c12b3197233cd6302b1bfe8a6382d52dbd989d9064b43b02c3ab2ccb35279180c58dd688aa9c0401b9b4b234e306400e8c6a93b3f644ae4c48c36945d99dd13c4b93121955a332a7a4f8d8396a9a8b4d33c16918a58639861a096a0364641671ca9c)
    (by decide +kernel)

theorem part_0_0_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨10240, 12288, 16384, 24576, 12288, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5eb6715c0a6e896515a1e6223157a861db51121262dee5be2af74cd0ef895af04e700e6f4f28ad2799c82b28b6d072d40bb8ab930ef32f193)
    (by decide +kernel)

theorem part_0_0_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x29a4f00994f750ab39c264d5bdd8959497d2e92e290ba76ce1d8fd2840c98b75c)
    (by decide +kernel)

theorem part_0_0_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 12288, 14336, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc2b67c04f3ce6f74f40374a0d38b8bae4c48c36f2a674985695639e25cc06736d2af05b8e0c5bb418734b)
    (by decide +kernel)

theorem part_0_0_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 14336, 16384, 8192, 12288, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2ef7d609cb8da1e38ba699d5e8840e0b48256e6768810704aae0301c15d1229c9ea21f67a99d4c18812be8d0e0716955c2f61c18a75698f5ae2b74d18a189d71c398a3c1a430fa93a2c1078314e9)
    (by decide +kernel)

theorem part_0_0_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 14336, 15360, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x23aecb202b1d6019a79ca0d9de6940c329accd9c8241eb2a39290e873bda192177b961d042dc0358d6754a60f0392d4805aebf66d4a6e52e9d574c5e3e94ac6075c24f9b9b0fa906c5a1d9d90092c1aacd1cd827087bd12b185dde9ca5b84de4660d009f35ddefb096a48c16b848d8c9c726aec94b670b16974c)
    (by decide +kernel)

theorem part_0_0_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 16384, 24576, 15360, 16384, 12288, 14336, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1002383e59b0e3d93b4135b70de3615c8f4a62c60960bb7500896b9854c0607602d1cef184e9391f047162bd6b0a39d2c58c40b61)
    (by decide +kernel)

theorem part_0_0_36 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 16384, 20480, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a8d1867a012356c4270d4ccb49b6232d2303a2018e8225edd7daa1d1340201c135a472c01c323ca4d1e8d32d4f201348ddc985d531a40a980c248cd96dbbd66cda60865b1e9cea867771b741e3f106664be3ddf380524620db2d11a0d5167a3df01096d3d14d17633a637005a46295e6178435815065f136f93ca8123568e63c98402c6af49bc4058d525de42d018d21556189a3aac1c900b50dd8029c76a7f69b6449178c3cc960e91653c634656c50c40b4b)
    (by decide +kernel)

end CompactNopert231

end
