module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 178 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_100 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x546cd24bbd8231aa13a406dd0570d53267140e16d30696dca04be04d62d41b780178e73684d3895664ce105a75625d46e1c8b685533a395c102d5ab0a96cdf341356a8c26cc3b7bc102d389d5219cf3134ea803153d2b53ce3d0b0389ab3bb1c944f1cb33306169caee4ab734d03d2bead5942ea8d3114e5a5c8ec25017faa32d2f9bc9e6f4aec3b51453acedaef74a9a208276e6ac5e5f705d65b298513d8a7fa38cd4e88f73d2a413d8a74f53684c38558cb3c71dcf30d5a2025fcd594c58832b33a6416ad5477cdd88a2da1564a91cc97bcb83db540365843389ec5065669bb75f737b441751d114134d7acdd9d7ad305c70cf7304e87c888b3898300e32d44ed5882ec69c8)
    (by decide +kernel)

theorem part_2_0_101 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_102 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130c259b556dba9e7e02957d4d38b5d4d96d34ed601d73198b38b5d6c51a9166d5566ba62c42ce0aa99cb6134e5560b98130434daab979090e8575a5a2a6e252ce0d3cb100983c3cc6562dc6b9348cce5678e8c809821664fc5c02502d0b18d2d29671433fb4689c39674cad173c561331003d8ae44d258a0c387ac66e71e7971bec7669199caec2ed3e2302fc6eb1598aea4d9303f1eca40a58acce8bf7d58c514946eb8826130f3708752b5230da6462cda7750c25994ea614aa0b4b3026b980c59b4cec573cfb31c4a9381f1d907bda7f490d38b5d8e450b1bd23ce25748ba1ded2cd62c4cad5f39bd289cc575c4e04)
    (by decide +kernel)

theorem part_2_0_103 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xdab24d494e64447acaec0669ca204a50acf3d07ad33bed93f17eaaee69ca195ca8ae4caf6aae729416c4bb573ead5942e92b412c13299ab55a6402793344651e850b9e2d2ba2d3afdf8c716acaea8ad76cbaa73ac18569ca277f9e814a8c0797aab34e50bb3416e42862d81a6c201dab285dbf4bc200472af93da75c94775946bab50a6ace62cacd620a1c8e7ae450b56575c28490caf6aae270026130f2f59cb878c754ca18bcad31a9c9335251053850d8aa53be58b17b5713736f33ca71d6728b2c35c8072c5e6759f85712aad36bd4b9ae215426130f427e6651e7ac58ad26aa31d90749e859c52746cd3544eaae10d17aaa16f1162f5537f4a5159552447f7e51f22ab4742b89556883321e45de038d9911d71315d714728771ff0a2f685d6c2ac4e3ba7235eb2b7d37cdc6de20c5ea92ae8b36858ad54e36f1162f55a793188315aa130f8798b980e65b562e9334b9918d38b8b28a53015e03ab91e3dc9e03167159a5499d9695d4296ea6506345e576419c25c4ca809ee0082c8da3e15c4aab3d53c8b15aad451cb972e04)
    (by decide +kernel)

theorem part_2_0_104 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
