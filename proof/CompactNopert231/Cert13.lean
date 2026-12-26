module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 13 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 12288, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x131b878071a8218553202a1b8bc8f42a992d5483733543ddc4f28e514baf37b4292d2ac471bc652d214032ba3c98b3bad4)
    (by decide +kernel)

theorem part_0_0_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_0_0_52 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x130f87a779928a4eafdb46f0ef7c922b485d91e76fdf18106562b48dd31af3d23c52a936224988d532195fdacd5a06293ba623af91ac2ed2a16293ba34cecd5a26275620daf2468989d54204c3e1e6e6b8626357516a48b5693cab1dc3a0e19591cb19b159dd38d65e060969106741c3266c56734a1a36b6d4db99e2d4ba0b3668b1f40ed6aa9cad8ace695af9aff6b35a878b4ce8623)
    (by decide +kernel)

theorem part_0_0_53 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x987c3cce62ad52cb644c56371b6fba846293aadbbbbba7f248e7c907162852b3c6104b2b98a67897b8f48ab8c18315a9bb25d4cf152ae36d9cccb5a3ba41a4ebae091b6e0359a7655bbb70e6353ca09749aa76ddf4b79a2d3942ae50686572c9dbc92f911d6506add1237631ccf16a8f3cdcda7dc426d43c1a97534130d87afe44714a6f2665f5b747634ca236df9b28db6b36efb7998aba8ddf10b4e38c16995ead524c46ab8f60be6d7e8cf70ce2703b00db0a2e19b4a305a4e6cd802b39b766276e390f28a5b703e67af92dedf6b2addeb8a79416995c6ae5bcb9db18bf4854f283532b8ed21dbda6c379685e3ac1beb9b1e64488d35cd3d5a3c60d60ed684)
    (by decide +kernel)

theorem part_0_0_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 8192, 12288, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x24f3edb75cf83af3d22ae51486556da7434c56a8)
    (by decide +kernel)

theorem part_0_0_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 12288, 14336, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x15f344992d56460cc769d8f97c36a4c627475ca091cac8c196bfcb6f937efc006ec2eb9412395b)
    (by decide +kernel)

theorem part_0_0_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 8192, 12288, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x618354fdbd69d28a45d32181db3578844a97201691baf9c9f2759abd420dc5107062d20b4c)
    (by decide +kernel)

theorem part_0_0_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 15360, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x154de5e78e166d6da4b384c9eb759460b27bb5884e4a24e5ad7ba3286a53258c12b)
    (by decide +kernel)

theorem part_0_0_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 15360, 16384, 12288, 14336, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1629ec2d13313609b26430babadb96a36a990d5523ce7de8c5a8dac9491ba2cd5e2706e6a835a40e9)
    (by decide +kernel)

end CompactNopert231

end
