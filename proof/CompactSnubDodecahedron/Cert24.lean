module

public import CompactSnubDodecahedron.Solid

@[expose] public section

/-!
# The certificate, file 24 of 24

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x387633103c1d8cc10f7432ec1dab92b37f145ca57f3264dabacc6236754c313f11f30e6d3167450c2e4f38db4cc84fd948dd4b39194a6c45735ce775557b23a2291b5573c4e744442e98e8d2a8672cd8daa9ced675a3beeabddaab7688d8e4baec274c51c2a4e76bcedc25835a634b543b525e9c898f29e288c4f79e16bc06ae35187633013dbbb8919448b3420dac97923332d6ee82e21d8cc40f4a62cf3c5913abb745a5a353ce25932e920b6dec18fcbe5ba306c26af50de8d52dda42cdd66a8430957aa11f7ae34c31d3f47511015c50b9d31963daa3ca290d71d52ee3567414dc8ca2f8a21746ab2a4f2507118cabc98592e89a8d110cce640b672987997418addab381542a1446a911381d8cc04f504d4bd253d3ec3e9541f31bddcf17330a0c68ee606a32721749ca81ec93472c0c743ad38963baeb71d78b8b4daf2b10a8e6d13d6d26bac0b8a4c28af5aaab1981d8cc04f670bca9b3c31b8a3dd496f3f02d8c39b20ec4eea470deea0ae321c3a588052dd2bc57531e1e455da9a3ba882d634b6ee03f19270f2cb295aeeefcd342058f6c619a06e18b3ad54d4270f3bae44512950af9ca1ce74d128913eeb7654bc5adfc14f074793d49a23b0b0317774c6daf2ddf4056cd14d2e7a3d6aaacacd0a1ccb10c4af77834ea389ec0d521cc64eda929b8e59e82ba3e0a0d44d2d9deba95b8816c68295a90757510e2b3ddd283ba92a7867774abb5b366f8874dcf1ce85709e09919e4dc26d90d7179d913a389ea4ee50a79930dea4ef04b27eae4231d39cc182cf5b4a0eb3b74485af2bc4d7b06876f2b65a0eee23dcaaac52053a37b03be21e401a553ad7204d5ec290dd525beb87b68e4c3b78377e53d8800118f3023219e003bbcb8960f00a8924418494ff467aea55ee39532ef9f5394dba979d9c5fb772fe3b2172aac046ae3f23b2c2af5aa86e8cce7bac62543bc55fbd688666fab5bbc2473605c74bbe1cbc83aa488b6d1)
    (by decide +kernel)

theorem part_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b189819e)
    (by decide +kernel)

theorem part_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b1899389e)
    (by decide +kernel)

theorem part_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b192b8e1e)
    (by decide +kernel)

theorem part_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x3b0f2b8e1e0ec3a64e2783b0e9819e770ec4e08783b13881e770ec5e087aea84fad4339495f30a2641d8bc10f4986789bfc96afe2264eb7a22573c55f444cab9fb32c2b8be82b83b3b012ddf4439c5f75696c6bf2884516a2639beaa12c50871dc3b17809e0ec5e027b846c7e843f9495ec0ae80d75948606af7c53dd048123d87259284ec74f1b6c67ef22bd015d3b20edd26f21eaf60a6cad74b2912aa1fbc813bdc15cb1055fcc7dcf576a625bc5522926e786ea7132e1d8bc40f5ca50cfc92726abe2099e218294dd629c84cc9ba3bc2b9bcc89192d782cd69d82c3d92abf4643ef813f91850cb83579eef6eb4de6fcae891c2c5d66f36512a56c6f4ec5e30e4a1f8a5298b39b990f2429787833b6ba636843f9915e28d30ef430bbe64756fa6ed3807ec3d92aade6da842f29abc209b8a6b17841793d5706a0ca82a914b393c976a95b74b8947b2555b88bde996e0aecd718bbbd28b9cf21b2fcd07d8cfb0715466e770aee2bb184ee1b38ca6e760aec585006b1724dd1288d4dd3afae6e32462cb9405acf64c5f0acf89a2bb2ed2082e2562e64bf04adf9f5c5e6c9cd96e551aa05521635179c4c7628fdb172e86801688d5f1c261d97a4b9379c5f4a5c6ad829967688993439c68945b655820e8f629864bcd1292ea6f9485cb9357d02d582b65684b4472e8cf77b15c4ab42a482dd39eeb7582a8c7a9da44ae8cd768f9289242f9315ec95645dcb18de4b55b68c81111a)
    (by decide +kernel)

theorem part_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactSnubDodecahedron

end
