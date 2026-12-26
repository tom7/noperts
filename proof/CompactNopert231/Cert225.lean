module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 225 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1f8be91ff26d3944efcf384d395570d6e2da2f0c7c4b34b64b4b11df0d79c41964711dc228d395180be3e640b526c805c6073af6780b09b7172bdcd20a9919de0683059c33ab273904d22331c60683059c47eca1dd1bcf7fec9aaed79caedec998af075cc0ad3904ea4e7a4169d570563a08cae3a706d990e94f169710094c79f19757c020af71c92838382ce1f6414ee1f7325c0623da26e2cce26b3134b92be80d0e0b389cb972e02b9b3df3d99dec0ba5d0216ad570e53d86c58953b4b38b1886be2d0c88042da30bae2ff0ada2484ae4e5d7dbcb696f62056bc417671b4261c4ab35bbaaf4185aa3bae074889ab4e75b272e44c1a46b8f78808374a4769ca166234ef9f4c9a70ab0260c1648c3b6e6169d1803e868388da630c5a76619b47b8fcb12d06d3942e996d84569d2866c826141648c37b2616ad2973e09850593cc7b79369c2948df2bf085a74a32e70358b58ac3a4bb4bd6ef185368ad8316ad47a6008d3e81bf43f18f3ce100ea8882eb994762b0ce8678b52cc19f3c76395c11a70ab0ad580c8def953a94f62df24ea8b44195db9214cf152ae04c282c84613080b2)
    (by decide +kernel)

theorem part_2_2_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_2_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1ab9b2d1633ca050bda76a4f8c4aa3f3c411338ac5a70b511466130a0b2497bff431784d3c46c5670c5244609850593fe6709a70a508d9ac9a23c5a9473671a89c22ad4e8e0c152ea5a9e6002cb169dd24a139c102d3ab1a66c6ad68d65eb6c814b17b4f24279c91cf2d8c2d5a914d99b0dcb320c316adc936d184c482c9da99997d8c316add6b2688f16a900d9c019544619d6977c3f96a75f4fc068b56a386a91aacc5ae33ad8554cb4d82d489b0923459cb6248a889532250aa4b2fea5622008862c93c5226a3436e7fcce134e154caf320b56a4bb19442f71aa353ea4348ec43e4038a2d50658b38868e94820a293b9217ce04c482c84)
    (by decide +kernel)

end CompactNopert231

end
