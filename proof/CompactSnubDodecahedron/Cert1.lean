module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 1 of 24

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7631f0e16)
    (by decide +kernel)

theorem part_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b1988f89e)
    (by decide +kernel)

theorem part_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b198819e)
    (by decide +kernel)

theorem part_0_4 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 20480, 16384, 20480, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1ded581b5488973524e76ab5a0deb52ea4eb9ab03c2e2e50255d83aa43439c5507c69d3e502555df1e550d50f03d21d69a80aea694cd5e4972faaa09f8ae2de192bea4cd216c451dae76ac4db30b38f32ac5b2553282d3d8ed71b5596f230954e4cec6d55d0a6166721f8eb9811a811f71ddf5b5e58e96cd7c62f519e8f6b9aaed92dec32d19d6aeaba54e34cdbc3cd8edda8cae780eee7401dc5c936bfc4beba1ce2f3b30e0b679f282b05c979d56d5c10eb5759d919b479541f33d6d1b0b5701d3a08418f3239a02f99eb5755dbda5386b83b5754e7633ad732682e63767dbcc5a0ae85a674eef8b5e697540b4a76bac5087470f0f9954f82e180eee96c582e3ab20b849ee86dd487e81b452b4d74977e70c6d5c09553435ad15bd36abe4a469b017dabad29cf7359735d158a2d49d6e050305d674603653571ae84aa05edace976f3570a706076baaede9a9c2739e19aa03aa42114d9961b7b6e3136b4bbad5756b3b69b14efd5e27ad6b4baa04aa522354df9129208cbd5d73cd3817dad2f294e91744530d3af679b9a36b1c03ce2d5d654e96abab6a91d6d6b3a6cf3394edcd6b571df0014d428f1e89c15402d6d67e382b8b751cf936a95d587630735e9555834eb5c5ab7a2f6b4abac600e3fdf6d3516b5e5dd36659f89446d5ab9cf8a0a6c24bd952b302dad67e705316a9a1ad631ac546a0b1d6aeb3e02031972fa5a3da2659a5d7294490b394952c0e182b2f45ef581765d3992a8315675fabc2b1af6d758096a695b575a1e805edaceb9a01bb4b3f97f42c7c2a0df536b4b568faa7babdef2d71eb7b6d0204a8e01cacacdcf6c6a05ed2ef834176036524cd5503a99ecc72c2a05f5c6d2f6caccb256186977e6ae05030bda5e711a0f920ec7004b482a7a17807810f56948da69f8fa77b8cb7bab476caf0671b1079ce8f66e746d507c876d5c51eceda55966b5a3af4a6d7970c44ca9595cb8d000d4591ecf0b5597387115d5bac5deb5a5c0446d1e871839769e782a03b2dc3af7bcdb0faf44cb866f2004ab1d2685d41f3c15945afdc4e0d2d02819e0d3f2c45c587638085a6849bd49e0089b43af4d4e0dec2e41f0311b38f2dae1154cff676c86783cf8bc1947cd076382059a)
    (by decide +kernel)

end CompactSnubDodecahedron

end
