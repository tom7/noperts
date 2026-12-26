module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 45 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_92 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 20480, 16384, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb633013cfac62c01c83ec56ced051918338e474d408079c60be2c05013ab8658270b633013cf84ad8b7aa4d5b3430ee66dbf68ef4a9c60531c36884cba85d4ad54393c84cc33cfec8f266db436e8970e34b77885759db26c5caec19e7396cf42da130e025da5d23490a7a00862c3ba985b19809e7772ba0d9647923aae3c5bce415c4a5abac8b493f935e011db5d07b6b04c8f9d0dd0b9b810632597269923491d4e942dd7391b93755e52ed02991125b87906d298ac23b8d129abdb9a2c04b9a6be681e6b46ef231b4ac01d35362e52d1bc566866ee6a01ac6c53ddc45cb4c71862a51b5bc12c868372eaa358325746cc8a79ac46d7311652349c15a8186d0dbee4454c72b4a1f634618ff5d86a458cc3746c54b2b8f1333aa2a1995455c233ea5a41053a3665d2a390ddcb08a813629515820228d5794e63975d7d19ca6034915346e54314ed6b6286df82bfb99a4caafc892b97a3fedbc2d41ffe26afd67ecc2d604f90dd1b3228080d4ce255ee692502e852abb040451a180a0268423)
    (by decide +kernel)

theorem part_0_93 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 20480, 24576, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb633103c16c66087b6879e17b49c8084870ceff447d23b21ae439c8ea82121c33d85f0948c1c29b1b9234c34f8a1de6911b75471e7c376b1a57d52dab197ed15869bbb1231f3d642ca865586c430737e9b82ea363c9219b4f7e1c33a210b637043db860f1d9e70475610997bf08b8caad27484cadd88981f917b2725c74ed214fd56d3627aa42ee4ba44d839a5c8c6bc28c73cba1b0e95199b8623e10b7db7628d88e15746cc817be08bb3eeb40c9238f16ec564777733560dba606454dc8049deb6fa7048a05d1b5b91133198dca6ceeae6814f7ef0dd2b32f7d03d11ae5b8a19824d5c2939bad15c22b86a8cba7736537ec3180151b1974a85bacc083d3d8ad2d3186121c13b07eace58a61858704eb25cad24eb9bcd02899e1c33beb521d343246ea87b13d53a235d9ece202f5b1e1d25211597a8205ec3f421c302b7ee98e6b8c1881ec4f0ce95d8db0a50db012708f2e0ac070cee31fdd2db987b01813ae51affb5c93dfba5bf11370dc55b0e2cfb0fd59c1f0e36aea85faa5fe21ee993dd2510bf54be0e151b0dd082da9a49a6e0b18542fd507013fa88d99c76489323610abbb6c28fb48d37ac3b084cbfc81636ce9161986e9fa132ef6d2d334b23636a86c3f2aec5692bb374accab29d3e28fe13394e59d3f4255d9f2af9960d4c4330d5077590bdb476667c860f627aa1a3dcfc2589e1d540574c6f46b6278957c2e4c6bb167bf54a9a75d963436032ade7037d915fd7958cf5e11627a12aea1008a3)
    (by decide +kernel)

theorem part_0_94 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_95 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1899389e)
    (by decide +kernel)

theorem part_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b192b8e1e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
