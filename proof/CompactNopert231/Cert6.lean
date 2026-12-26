module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 6 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x29c6ec1ca69550e0d3334f2e7564020accc64ba9b019ad2e94ce58fc6df8ecbaccb9a42e98223629de50ad2aa2671dd0639a55518cb1d3c488223aad6b32b8d0032e2bb761211fe5066b4a016976a194cfa2d41561894cda1b3b684003730d29297442672186520919b1b75ad629268d7ce4783e5e4acdfc2e291865476dacd0538d40c5697557b42ba0b1b4ba2c6d3a5630bb3b9607a99946902aca03736dfdb2861563a6b741bfd863c5a51361f2c5c142e0918654e43f0711f22b9964b05eb4bb19eb38ba17437c95b3780c17b16395bcf188c2d5aa9c0e3d66803760a846e474c86076f71372145230baecd0caee48ad2ab00c371731eb6c7356e7bd891bf514cae2910658e505d34f40bd2afaad6b9856955c4e02610169618c6b6017461579ee7e7b3967d038314195bf358f166a6c0ed9aa06eb51c1ab486d4fb8fc8678b5571bb5d15618f40b56a7639bd56ad2be4d33580ea6b2e0d18657aba6b9b0adb314706add0f5f21bc2daf45c5a2755d8bc4b68558f5be91e0d55a7013080b46470e026988d51b414c46aa8004c9230abd5f4885691baa53ebab5085b9229385d2edd48f14aab360c24ac2ae3412b1a4e15546e02610168fdec7d0b1a316ea983778cd8ac629580e3269c2ab9b48482d3aa9c04c202d1a)
    (by decide +kernel)

theorem part_0_0_12 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x11531d102a616a46ec14921354d269d120b527767f3ced105a93ba9e92592c20bda97a4ae9e4db34416a46eac6742a368c2aea98b4e154b9cac24e693855be18852d189d339ee1a7154b41b5217661b5d2929ce8d185532157c6dcd2ce816b0eebd7364169d54c04c602d201a5d3591a8cf9db89e5016acef4091be88422709128d59c2e8098c05a3)
    (by decide +kernel)

theorem part_0_0_13 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2e99b20b54acd3364172d55018edfb4b0a991ed017cc0ab40e4e0e18bdab55d0b0bd1f8cd730641c878b44eefd0e29a826a9596d10cc2e86d59c2ea013180b4)
    (by decide +kernel)

theorem part_0_0_14 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
