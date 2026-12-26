module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 164 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_48 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1e37945985b906e395d6af173b4a9b26381d0fac7539db3a6d3147681e2fb195a354af05a73602d491a6a6c2ba04c99019cd3905294c4ed367875290469c4a98ed3a9757534b95037a780ce69ca4952aeb3834234eac50a65f28919e502b9a513a6256c362ace0f291a71baa1ab36ad7f7da05694627618c53ad263695569e756be52820da413b192e0ee394d54c0a59b4ce9980f76146b51b3315d34ff7331b4aa9813160b257354e32cdaaa1fd44369553114f4ece0e295c35444f322cc6ab60833dadbb90b390dd062725b08b3719d48d8422587bc7fa8ff7ce7257ad88f87d7ce77c9367bbb2ce3030ed112855f70dd75fdd31d0a1b32c0d19cd31483b587de9a90f0b9c56b8e677365ed4da71aa63a0f33ead2350d3735d7b7ed5369ccac518a795cc6d2aac37b0e6369558c070f2de65c3dcedbed4d3940b29778c9dac7cf9bbd94fee31a50696502ecc3466935568849ec86b0e484da67603aba41966d56272198f91134b86134eab29889ed54b0db63185a355b329ad6149bd1a7285d616cdbbd02d3aa536ed845f9c391ab395d6d2fe7369caab6001a4d98fe64b7ec76944e947e8eba5ec2e755a7285d6e44)
    (by decide +kernel)

theorem part_2_0_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x28f85230ab393d57466ad45446075cc2ebdfa1da17345e5c0a189d4dd6ec0128142d5a42f672d5a6ddc81509209bed558185b07da4d44c50dd613080b269cd1f0a46155d1fc250c0ab70db49a8a10154e326349a832b9d5135617402181650b7725ec192c3aa9a20ba130c0b274b2a5b8d5a4024e396cba264ff813d8a0cada72e1c8)
    (by decide +kernel)

theorem part_2_0_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 0, 8192, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x42e4bb68b5272cb2c19b52e973085e95630f2d4390396b79c692b66910657213080b203766c30bda9029f04c202ca251d3d5de0a2371533105d107f09230ab19d6974c334ab2e6219a554e34c6ec933185d95eaa331a42aa8ee88c0151d35f4092a9c536a5d5da7a625985caeda9e513da90cb318a80bc978ad1e827b52195319a54b88e3704f176451aacfb654d485369589ed4865a67ccc46b49f40acc27b52ea6e5cc373d09330aaf4c45c0b5eca51e18394751fa4613d89186d8c26101649b8)
    (by decide +kernel)

end CompactNopert231

end
