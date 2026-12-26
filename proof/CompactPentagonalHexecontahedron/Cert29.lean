module

public import CompactPentagonalHexecontahedron.Solid

@[expose] public section

/-!
# The certificate, file 29 of 49

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

set_option maxRecDepth 100000

theorem part_0_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 16384, 20480, 8192, 16384, 12288, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x20e76df54042c4aaf7eb7956d00892eff20e0aaa712e82714f3c5d7617d45cb3a09de4330424d06510800b3736d92e19defe3cea39c151842dd84da16290da13990c0a13716e8327060059b1c7ac98e480860b54e60c4823be02d8b30994e29647d4478976f1661ce404dc4aa138d2ac22801f095bf8134216c66407985b19901e6dd41f93393f7f6504d500975cbc8b236bf6ef5b30ba08013acc4184fa4426120802afa2534f4f3944042c4867466ec07bb02801209530e29467259c57a82402c4bad3aa8dfb1a80a58954768810934482a93458a340ec58276418d20e400ec4aa5ac5533348f0b200a22c13bd4ec469459bebbb6c6a09b8b120251930914f2c62c48200ea62721208ddcc752a6598bc473337049c58976313c933499e3253f7f65a12d7a3132bc2089960950ef29b82f157146b48a7cf2cde20f240d342ad19626520162b2134012a1009e636edba8c7f9aeaa3a12ddaf96eafc476d2d93a22ec64f5a85596804ca291285f1b11ec85a536170be8d096eab416b6c31b3a12c4bb8eb6ae4d4bbdb4005ca0bb3f6ad927446e25d1a0ed789b4851db8e626768ec70e116aa0a9412dd8b754be2b61fd19a0e630096bc5ba5d26318514e87d854140589743ba2f8858fa45104b7601d0da51292f24e903cc38cdf336eeecd1400252537a38874893c43ad8a716bdb8f7a0b45890128a9a6755e33162410076ad06b3c0eb8cbde3381298051762c14be5ab1460058255a2f57aa19628c00b1209d77548a96607c337eb86d8e6c74ef8582012f627871914e2d51f9b6eab4067547fa075a445827443d72002ce7102e6e2)
    (by decide +kernel)

theorem part_0_69 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 16384, 20480, 20480, 24576, 8192, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x50002ce198393f0dce100782c4bc081c82d8c041694000b398f41eccdf0549012316b3e03d1715923160967a04cf395b7208cf91b5174510279e02ca2c2b9d909160803b271002ce020b44c2d8cc80f3)
    (by decide +kernel)

theorem part_0_70 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨20480, 24576, 20480, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb6328f616)
    (by decide +kernel)

theorem part_0_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0xb61e8f616777bf48183998e7286dc3b2943ae94861e81c486040255d541ce84a4f40424386724886d02d89c80f30b624105a3bd9a06a797ab9013f0e19d15909046c448bb98af37e1c3027616da0f24b0443aa2c94589035a4ae52362087778cd52fe3b569f6032a05c3f2822a9efd5a136b9af50866c10eabee941f99659f6032b11975b45281a7bf5629c430735a55d12fddf50e2432b90e0cceeed07397accf3c4870ce89da6719c83090e09d8bb28e200243abec099f72a61685ee82c30200efb81751b8f54a3ab3a9c33391ab0b46883009527db20424d9e42ecb0326e6126a02121c33b3c025728a608f3121812b182996f0838636e004ae9084405b0f8819e816c3e23e279a)
    (by decide +kernel)

theorem part_0_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨24576, 32768, 16384, 32768, 16384, 32768, 0, 16384, 0, 16384⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_0_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  check_sound_between hV (fuel := 76) (D :=
    0x5b1988f91e)
    (by decide +kernel)

end CompactPentagonalHexecontahedron

end
