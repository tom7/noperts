module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 95 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_461 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf0466cc7296d40bdab720afbcc4b20b96a40f3b6fa8300d25cbc80c16acceb0130e0b47a547b9690d16ab9aee09c40ab133a9172d46950098705a3)
    (by decide +kernel)

theorem part_0_0_462 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f571c318a948d3aa52f51be62d42c2b4e523b01420837d92dc4571ca46a506b402a994322966d553dc7809516b50b07b9d70b17a9dcad6ada21d81019a7a0306f9da729061b6259e7fae0a5ea56bca3760002dc52640033fb98d2e530fae33000aa4d43b1af28c32e49fc437155947916ec205a35429eefac15400ef9d5600378932d9ddb38e745ce36fd3da518836b5132f4fc9af385de87b65740835d142f695d4f449d22b4ea8adc7fc1f1b4e51baa48522fc801656f107dbf7153d372b1bd2782cdee69ea84fad74e2f21a166d55457245097b1aaf1d4550e3be8ce77b4a0961df15565c249c3bf6ddaf569ded38412b9e8e645c729192eafd74bc5677b4e504a130a0b488d71b6d00f2ab9f4e6674119163e8d83d659539c6169287ec2b7ae606ad0cd79ca196015ebdb1e9cd6dc646ab63cdda728832ad4bb9332bdaaf76c0457b55709ab586d3955513013080b477f55543724e620ecc18b56ee67d5e33b21513d760bdab755a69c4f9a55b8cabd8204343c05150bb62f31436c944461c56555ca5783e1b936bce177767625b42abb5884d789383ce5764a05aded14ad3aa9f164595f4db0595d710098405a3)
    (by decide +kernel)

theorem part_0_0_463 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf0ff3105ed575691a9e98c2e595a866da19992e2155c09b8a77c5371c81744bd3b4976148e3902eac407f38236bf31ea9953bda104adef76c9042c5cafa3bacbb1a95cb5484c282d201a819e83929f99e64856ab18fa351af98e5dd17ace506ae2013080b47a6710c56ace6e2c18a3f9a2cf7433dc98b4fc2e2d0825504e16e7a456655c31e20e2b2aa98098405a3)
    (by decide +kernel)

theorem part_0_0_464 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x98cc3cf98ef988f15a9d89c58a2b32a6128c0ec8032908aceee6e1e5151d56a779b23c52a9fa3daf3319e3053a9e825ccb8a78a55284)
    (by decide +kernel)

theorem part_0_0_465 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1b7a2297a91f63549c6176260da9f28d31185d0572751999956f308a9246099808cf5cc90e29559b52f61a86157b69d20286af33c3f985435746249e7813c817a46ec304c71854354135b761a841545634b44e32134019ec385ea1baece8518536e8837a82ee6882a34393e19619b8a209ea0baf94d9e4c2a1aa14fa4e56d500a12b0b3cec8add8762c8a80c40943513f0be4988d5098ec3c4cd272df007d00a06640b35ae9c1d4e99456305b1770324c56ab5093e0cb2df85e18898ac619734165d1254303afd2f12a2355cdd56215a46eb779104d270ca18555d8b2ded2ef16b186e4e35080e8825788382c4ab8a1)
    (by decide +kernel)

theorem part_0_0_466 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 20480, 8192, 12288, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2c3dc67105aa3bb5225892f0c405ee68bb7ac17b56a965c7d9cda8c2d509de3a435d9b9d235420bb02)
    (by decide +kernel)

end CompactNopert231

end
