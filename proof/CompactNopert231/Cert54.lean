module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 54 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_216 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22400, 22464, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd470f4769b8d78958a713c817566749b3c555b19e1629a129ed3c820bacee1f42a42e6a9ed9da5344bc820ba159f22e0221aa35d7ed8aae97904177dd0006e2c5741d3c3d4e192dd05e413a4f14a325665d64c907022202f209d9d614bd99d89a1b62db36813c8175ac7b8b84ef97c5de52589409e40bb9b168e9369684cca93b0bbc85e413b82ce93b370357255ada77ac6a82f209d1f080037262f9f69c9e270a96682f209d3b530c8da56a92a61c48f80bc82767a85bdb2e5521e37a1b85e413ad1)
    (by decide +kernel)

theorem part_0_0_217 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22400, 22464, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1975cd75a7753022fa1f62800282f209d6bdc66e8e6d9c1c35494c3c820bacd8c4f50f9264e6b543369acd7329c7904175887472a10fc5c3d2f9a66f5278ede4105d1984efc71556e7d4ab9aa2b22288f105d9c08eaf634580cfc923909b485e413ad62ee871291328153cf21c43247882ef188a3385a4839aaa0b6859eccc591e20ba87ac4f213a358c0d8b6cda08f105d96b77661e92288aadac4b80bc8275657a6ed00acdb18f118af3fe9dade4105debc809418cc0251439bb3fa42f209d9a32d3e1b36b9aa8dd0ab80bc8275a596ee925167111998da2c3c820bb1497e8bd834da297a5cfbfabcd3c820bb8c40c55bb55913a28320813c817603e6854f4b2397d2ad55d539c89e40bad632e6f0eefcb5163cd23445227902ee2f73fc41dfcb28b091193855a0bc827589744a9fcf85c352e9a52f867a6de4105df40b7a3d6f446abb9d723c4175accce47aabb8989181e4498897427902eb2b29494339140d6b9ce61e4105d47db8006e0c5342d3e3dae192e505e413ac06bd561b8dea34cde2743cbc820ba47ac612d6162e5c7b6d1c602f209d8a9fb3748acca902bb6f15ccbc820bad1)
    (by decide +kernel)

theorem part_0_0_218 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22464, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2d29e5b3c5e963e61edede31a186c4f205d)
    (by decide +kernel)

theorem part_0_0_219 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22464, 22528, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3a0cd20bc6ac01f7fe4ffa950c7bcbbae040b9a56985f5f79b18eaecf3da410657e9709e412ab4c17081ed82db4d84fee5d3dd05e413a58ad0e9f33da82c9a7bca77979041744)
    (by decide +kernel)

theorem part_0_0_220 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22464, 22528, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc848f356ae66c9275981d198c728c97904175c1aaae540ead878001c0a692032de4105d8a4bf45ec304e3152301d6f55a9e4105dcf875625a5be67b579e269642f209d05513ddeeb495da78c658574eea4ede4105d2ef0c3ab241bc8aa52bd069411a6603b590e60a574f2082e84ecf8b6a2c3546358a19867a60a8e63c820bad297c53d31710d93e47dcd50544df359d2c56f20c41941)
    (by decide +kernel)

end CompactNopert231

end
