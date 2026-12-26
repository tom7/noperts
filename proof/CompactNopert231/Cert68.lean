module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 68 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_289 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22656, 22784, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3424c8f3577bcae239a5356b5ca710f20c2eee8525962e829cdeaecba06f205d8f10c3ad341bc8aae25562a6f29c5594c478c2e8d09323cdf400018d77ddab843d9f9c642f20ddf5b363323c4aa676ed3e8b4bda731b3d4e879061741)
    (by decide +kernel)

theorem part_0_0_290 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22656, 22784, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x87835bd8f0d9e40aaedccd194510f642f4481104bc830bba6132c446174e9d0ab66dee9282f20dd83731ae7111d5090cf20c2eb465c8c228a0c4c79f4eef20c2e953fceee6461dd0d57335c3c830ba0df57065852659a9b3c830bb17ac4e6f5fe7a80ab7162602f20dd70f06b7b1e1b3c815560edad73718eb44f0b4cf39790617555ecba17d8371365d0df0f20c2e8d31106ed7772a5d6126262248f185d07f7b836c68b3c7459e4185d893feb318dd0cd8579061759)
    (by decide +kernel)

theorem part_0_0_291 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19904, 19968, 22656, 22720, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f3596d8faa35bd120ebf606f2570a5ad8f20c2ec7368c916338ab8f77e598b25e4185de2b42e8a35b7aee71d72da3f91bb1bc81755fc2dce58e852ad561de4185d90e4b8ee2710cd3ce4711823c617730944a1f9685bcdd59d766f236ec8f185d473def85ebf4cc79f4eef20c2ecc5caaa1d2e9708ec9daccc8c94478c2e82b1dd6c68c348cb9348ef20c2eb50b2be683c529c52f646d0dc8de40ba54bb6af10a897d7d304d5f54a9e4185d4ce2913662a366c7a377906175a2332d02cad9a4d3bd4f21e4185d10d2a05a3bf2d4590ec3581485e41bbeace4c6255b6c5bc22765cdf682f20dd5d79fd16acd62b84e353d2748de40ba09fdee0db1a2cf1d167906176738524c48b4e68d9b4cd208f185d68b8aa7298ec63daec9b46e1e4185d4d9c076be39960e6c86d5b30992b790617539a726345ecee6c6679061776a129625d475ae5cd5cf685241ac8f185d44141fe6b5f10ead0d60af66d6565dbc830bb35f258cf68704a01426ce5990bc8375a)
    (by decide +kernel)

end CompactNopert231

end
