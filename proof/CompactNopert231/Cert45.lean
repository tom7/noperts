module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 45 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_160 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 18432, 16384, 24576, 16384, 17408, 14336, 16384, 14336, 15360⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x30203c63d051fb3ef70af3a1d511ed1bb42223cd32482084fdf311ed565272ce677289e4557d04ab98256102f68dd8dde4745d1a023f33d7db39927ad9765f1fa365ed20c41b66a40b8e8e12a9ca7282ba259b93a5324a9ed20c32c52340af439b92e1c09b74bf9e9f4c572f6904194d0d41044f35e5bacda0eaac8463baf4dd46cdbda418659a079eaa82dd659ba357b4820ca66d487d66774d02f209d4e02bd75b6899adbf96038ce6153da20bbaaeaf061789518197ca4da50fd23a494779b2588dd68eb427b4619638ed025ec4009bd59cab3949288d342a8fa7b4820caa374221e374c643c40559)
    (by decide +kernel)

theorem part_0_0_161 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 18432, 16384, 24576, 16384, 17408, 14336, 16384, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x101223cdc442f37135ea4c8f0ab1a79ba9a55378905675969dea790f690619646ef31815422fc3e526bb1c9c85ed1bafd0856dea4c8f185dff0fe15674cd9800009ae5242f40ddc679a845730bd03747699e52f5bb3c8a478c2ec5ea243d22e81b9285e81baf50a9418f8e5131ae61c2f20dd6b69c935b6dc5696cf20c2ec2cfabdce4d2d251cec7d06e3d37264bda418658e65685f6e837855d553de9a3498a142f20dd8d522a714f5a85e456ce0c2f3553794a5d26678e8b3c620bbca5144fbcc6b5289ea0ba223e78c1cbd5ae5e30c1159ea18832f29c133ada7bbea27a82e8328ecde78d6dec9832eef5082ee2e56631525ab2af5082e91c68108fd191682eed8e17904ec566ac2b727d347a841770613d998895ec50bd42743f958ecdd2d9a05e41baf5b616e20be10abc820bacddd760de20aae238cbca6bf8627a82ece72d1232d2b5cc943f67b3d431065f42a764fa313d4175474075901e157081d0652939cc1c5801853aed05e203bd04b98d8ca078953a54d776209e1565d1dafc23f3e213486381ea13b653a4f721c5403d42741e6e68b6407a84ebaeb9eca76e2061ecc27a80ee552b356258900f509d24ae42eec85708f1040ec5755cea0e19986c3d80f509dbb2d96246b6a01ea13a59)
    (by decide +kernel)

theorem part_0_0_162 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 12288, 16384, 14336, 15360⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1c889a6ce73ad6752b5e456c7635d5765bb1d5a28376790bda275e4191dfbd50b3ddf613da4779930a9e5ac3d971a81c4f685d6a8a71b3a0bb6551c309ed0ba4660a0aae6fc11ed105d74ef9068fa617b44eb)
    (by decide +kernel)

theorem part_0_0_163 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 12288, 14336, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x143af50f137bb0af8dca27b541978c861891ae8817a84ed87345e203542748)
    (by decide +kernel)

theorem part_0_0_164 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨18432, 20480, 16384, 24576, 16384, 17408, 14336, 15360, 15360, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x194573c664f343ca9d6dd2a2eea1017b542976b8d9ab5f2c827a82ee5506e288278552ebf89e20aaa0b465d29f7d43d3563b004a5c703daa14b89461b30145868b002542c07b542961)
    (by decide +kernel)

end CompactNopert231

end
