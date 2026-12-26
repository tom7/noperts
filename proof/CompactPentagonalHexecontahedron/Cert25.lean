module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 25 of 46

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 20480, 14336, 16384, 20480, 22528, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x262a297392ae81199b0aeb6ecad5ecc3a26accd9708ebd7d0daf498f67437f06040b28d999b2e4c884b4de2a93b52ca0eefc9aa01ad5e5b2c9ffc351496b0d6a5400c9f353db38ac0d970a1358e0f97b4a8dbb21c9577b35c52382ecc50503284de664e8c2110aac7df61ed298753a1a8370458bac4895b314c757633601420296264c4f28d6485d98508ec93b451b06665522490d7a4a0d8334215d8e3adecc066bc9d90c89c990f8286104d8f0b284e35d36fa71e15199b2e11d9829de5e29217d4bb36229efe05b5aa8ce58a8cd7b4c636d199774aa315cdd4a8aa94e5e428d97540864969075fd95315bb34666413a80482365a9fe49998ae95a8c5cc8c8fb5356ec662b012ec0245ac8c43866c78477a80b26114dab0089f462e7422d7c25241612419c94be8f65f75d4b494e599b2f6e1b2c241b90dcb495ed63b1768cd89b96291b9db8fa6bc6a5e54336eab8a842a51b540cc936c837283734195723619b175ce8698ec3104aca313ebd10cc574afe44a3e2866c0957f132197e6897649da9522f43714b8a773bf523315d2b008f935710bc1a79056114d917bdc16c1e21404d128c1c6920474c569702ea4e02365b826a1c4817dc25e37e1b585d1c6ae583a626c885b59792c69b07ed9d4a6152a09b7e381308ff73d4182cc93c309a7d860c4d8575c4b9f1ddf9aa0dca0dd8312215e9fc0fb61e5a690ca56edfb30826ccbf0e05c22c2b27ec412bd3ea7e6a19aac15ea02c984136a810cc3d3367e106c5ff6a42b575ab73a658da0d7c64bc566c4d8ab72e5ce4e5ba62adc4a4da03c4a195c62ecb3308ac4d91944c260d03d0bc162b7013d40b410848519bbed585acfc9782e98bb19b233153128bbab6e53036e9ae23b98a3605501e985fc1615ab4328f452017d308a0e5bca0d2d83f62842ca363d945485275e56104d99746e6d8aac809fb156249202578e11ccb160a887c6295896ad5f7397ba491934f70c65fb122e8b68cb633305d2bb390cbcd0a6edb0540ce7811b18557625ab9f24c9251f0af8dd08e65fba56e9e4de1db9bad0aca82e9d0218d1)
    (by decide +kernel)

theorem part_0_45 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 20480, 24576, 12288, 16384, 20480, 22528, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x789819308642ab25861029b0320814d5209d72c1029b233d0205362)
    (by decide +kernel)

theorem part_0_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 12288, 16384, 22528, 24576, 16384, 20480⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x1272e5461198558520c3c5b500814e080b4)
    (by decide +kernel)

theorem part_0_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 20480, 24576, 20480, 24576⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b19809e)
    (by decide +kernel)

theorem part_0_48 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b189819e)
    (by decide +kernel)

theorem part_0_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1899389e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
