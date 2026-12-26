module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 77 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_333 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22552, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1aca97a58d5e40abc2d3b0463f124d6f73d605ee572892120c6d79bf9d9ec2f72b83401af37eca0eb217b55b28800c377376b333eb0bdaa9e880aa6eb63bcd4a606c6b599a6b13c8177a202a9bad8ef352981b1ad6669ac4f205d2405b5e43b1536b6ea430669c56a23b79041774244b072a351aee53aa5463ad56ef817904e9e880aa6eb63bcd4a606c6b599a6b13c8177c80001b49091c5932daa6e9e732c8f105d274244b072a351aee53aa5463ad56ef817904ef44055375b1de6a5303635accd3589e40ba584f50ea5d08dc5932daa6e9e732de4105d2356c3aa6db343b0173f57e3c7cf45f817904ede51d1b98bf64585cd2aac6a9e8591e20ba00ce80e86d600b70bdaaecb205c5bdf6b69ba6d85ee5460d006bcdfb283ac85ed55601da6b5c17f5b427ae643e5e69558f2082e81bfc28ce04cc38db45c982e76a9b617904e9f210006d2613d43a976a9ba89cdb13c8174b30f1b145a4c039d9534dbfb134c1f1e4105de00146702662c6ba2d4bf73b54db0bc8274e5096839e360db44d6b90d30495d89e40ba01eba1d09295fdc2a919465700440b0bc82762589d7ed49986ec8a591e5ba534f2082eb)
    (by decide +kernel)

theorem part_0_0_334 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22552, 22560, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6fd5581b917065556540ea79d6c73f04f205df222a284cd34671713b0bdcaf004df1080c5fb589ce7817b951600adef04016815d3c21bae7855c1a00d79bf6507590bdaad9440061bb9bb5999f585ed549d56c131a0d629632132a64851fdbc830bbd0a154dd48f2e54a20d8f6ad34b647882e920eab6098d06b14b19099532428fede4185d5e56dfeb5279c701a40da2f7f19f4e3c820ba4238fdf518523100f4be767562a79041762f7715b3c37d1ad1c04fe1e4105d7596605c2dccfb5227fe639e156ca20030ddcddacccfac2f6aa6f8474775b3796b7f2d4745cfe63eb827902ee8412c395351ddd4eab8754a4a2d89e40ba4b3071bb45d4c3b9dd538dc1b104c131e4105d5b5e43b1536b6ea430669c56a22b79041748545fb96eaa5196b59bb9871a51a8a63c820ba151e127f2d1a328d9ac5688979041762f7715b3c37d1ad1c04fe1e4105d642)
    (by decide +kernel)

theorem part_0_0_335 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22560, 16386, 16388, 16382, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf204c76eaa17915)
    (by decide +kernel)

theorem part_0_0_336 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20024, 20032, 22544, 22560, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x196095f1356a0e04ed3617b95)
    (by decide +kernel)

theorem part_0_0_337 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22528, 22560, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2bc89903dff8001f18841df4687ee0fad6bc6175e4098edd542f22ba0b5ca66e9cbf4729183b6a64518bc13c81758)
    (by decide +kernel)

theorem part_0_0_338 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22560, 22592, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xadf1c3662ef6963a9e23e8839417b44ef419a4178d57fe2ff95fcf353ebabb39d120637653ce0e17ea694a40e7b4820cb802e314b9f43484ef4bb1748de40ba20)
    (by decide +kernel)

end CompactNopert231

end
