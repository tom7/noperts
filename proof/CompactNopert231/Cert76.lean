module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 76 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_330 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22528, 22536, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x802c044d7ed82f22ab738f589362dd10bb33c5f44e9e4105dd8475719a1c0e7f6f6b696644f205de910aa6ec63eccda5d46e72850db0bc8274ec23ab8cd0e073fb7b5b4b3227902eaddc7d886c37485b338c5152f2082e9e0628dc1332c694552eb9d54d417904ef490aadd98fe66a5c8ddca286a0bc8274907a40a9bb63f34a5d1c7294390bc8277a40a9bb63f34a5d1c7294390bc82756ee3ec4361ba42d99c628a979041746c23ab8cd0e073fb7b5b4b3227902e92b738ed8835edd10b332c634529e4105d216ee3ec4361ba42d99c628a97904177820a3704ccb19d154b8e7553505e413a72205a070b3ef63418844d54818c2f847882ee2133ee9d6c3ba616e668c48aa23c4177618ea718d0f02cfe4fee9561505e413a5772b26dba1678e8b3c820bb8868eab6eec2e74722e47882e93e5800daa0ce2a64d4dd93a491e20bbe5800daa0ce2a64d4dd93a491e20ba7cb001b5419c54c9a9bb274923c4177cb001b5419c54c9a9bb274923c41749200fec00825227618a69ef39e248f105d8975c0afa05d0b667622870f2082eb)
    (by decide +kernel)

theorem part_0_0_331 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20024, 20032, 22528, 22536, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19d01d0dac016e17b55d580f16b5d0070bdaabc8131dbaa85e4575603c5ad7401c2f6ab90b9680e14bf071a2e2249ab4800611691e20ba70919f71edbec64c35191d4dcd09e40bbd2054ddb1f9a52e8e394a1c85e413bd202ab7663f99e97a38728a1e82f209d3b08eae334381cfeded6d2cc89e40bbd08e017aba26c4bda1c54fa25714c6c41ac8d65971b137f9e3790419493a60ebccf6d765e64398a3722e84f205d815ba44e6e13a03d9c2d3c54a0c4f5b5e20bac0)
    (by decide +kernel)

theorem part_0_0_332 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22536, 22544, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1ab01e2d6ba00e17b557cb163c7a50bc8aac0bb436b62fb3680f58c85cbfd2b71e4105dbc100340b896744b282f6ab94168e7b616d4d6e453125c89e40bb94168e7b616d4d6e453125c89e40ba42a47b65d394235a1bab0ce985475bc820ba760c755c61a170327f9409d2d61ac2f209d0543f4ba3249d9a1016459769553c820baaa70541162d113ecd62d44cbc820ba6344300b3f37de47c745087693010bb1e4105dddb1466c1666c60a277db90fd8ab0bc8277a40a9bb63f34a5d1c7294390bc8277a40a9bb63f34a5d1c7294390bc82749c859681c2ad88b5ecd45f8b1a1c44e05e413a0297f7de826afe08b05abd532f2082ec0956f46e5365cd5b588d22a2979041758)
    (by decide +kernel)

theorem part_0_0_333 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16386, 16388, 16382, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd654bd2c6af2055)
    (by decide +kernel)

theorem part_0_0_334 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22560, 16384, 16388, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x146f0dd796cfce00746f7517d0bd627b42ea8dfe5f45136c862fdb1d5f2f2082e9)
    (by decide +kernel)

theorem part_0_0_335 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22560, 16384, 16388, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x76dcb058ea89a855e3878efdd42f22abd7dae565cb20cbe1a1349af8f3d4c79041750)
    (by decide +kernel)

end CompactNopert231

end
