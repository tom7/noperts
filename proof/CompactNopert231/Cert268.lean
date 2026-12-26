module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 268 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3eac7fd0468c4af4b19e4fa78194bfff20334a313bc1e733c119c9b541d18e47b24604342e86e6a4005b5c720a5af8d9d9dfada865960569ca314a94bb3a342030c6f586d391d0533270ec5042cb034cab204c97019ae29062b4cd6a21b4aa96801d67131edbf9111d5c4d48dee3cb33105044be8ac2731766b9b8c94971f6dd71fe11c4e6a5d03bb5b763b34af28da513adca01317879a7ae57042b86acdcf5ae0ccbd072695d2b38d522c9aafd5cc8ef2c956b044b46279fefa46bebee816e1c56c8e577882b170263b0f32e23426b5a1f10d7c3ff1779744392518a54e44)
    (by decide +kernel)

theorem part_2_3_52 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1317878ecb2f8b49a42afd0f51b863b31782066d48e5388d94320e57cc8bb6f5f5b00d372eae59b9230dbdcd594e21da14d251bbc97656f63a57b410b348ddeebe9a6e3e00681532f9163a4280921e40c00a2cdc91cce75b7101a4de8b8c8e387ac2bf873ab4b36a44ef910665cbeb11b3285d4d2f1fd1758b34a257cfce35ec8e6df051c9dd863797300ed9a4a397e977a34131d87b55d5a4c334aefc7d5198b2c0a619b92efa2f6b36b9a6630bb113d8fc60ab0362a22617a4390dc01219b92396f5da4d5c2cadf52cd237dd8fab69ca2776969c5b22d533938b2b90ed9d322c9cbba98263b0f535a4edac53613c9433211bf115c26727165e224b45d0ae4aa4263b0f2adb731b9225d95b33f3621b92556937ccf972d4859352e96a27234b1a1e9cd332aa131d87ad307059c265fa1ad19cdd9d34943284c761e5d0dd836942bb95ca28dc8)
    (by decide +kernel)

theorem part_2_3_53 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x336d8415096f0b9ad31076f5e01a2e1b1d4d105e6b7de316e168d67305f1a8d7a84197c98d0b7736c539e50318c2ad7a84197c14e6622731690cb2827b58efddf0085e1e8ff8fb25082ad19149b6a3c52d8d4fedebc0385ed50a53e6ccd8eb2617b54ea899da5760924816de056bd620cb0ccdae6f6855bb1f16ee044a066f6bb218d0d1d6a46d18db865cb18142f6a922b5e9696d1c67710a4debb0182f6a452b8aeeb1b7188205ed13cda7c5c888429546c827b52eb85bea00ee5dc3ad36580323414086cdc20ca949f320c2d12cc9728d664185a2552c61b444d319b3d7302b9a720a56e4b4c320a8ff2bb9dde6b61d5420aefdc62f17f042f5cb524c0fbd72c27b1499fb9ce685a32b7cf1caf9489eba613d8a4ca649315fb413d2ac79175b234534d0285ea13bd87eac9c6bd0e19a958eeb4e6c6faf5897ae09beea8ef5244195f336eb9f3c5af9e66c9016ec6ecf6b1220da68b678f173134c03e6cb0157664cf9b5220db1981ba0388fefd5fbe9e6a97c3bda76b73409ee62436b9936e3b6b57205ed13ba539a382066d565f56ae262805fe0074bb5a794c0c0a6e6065403657b504d4ab1a69c8)
    (by decide +kernel)

theorem part_2_3_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
