module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 190 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_149 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2ed7b4b706583d53702c5ab39a507e596172c57a008195649f14bd5dbc916380164c9c6496c56a3983ab1b9f4830c56ab6a856d2a8da6f5498a714a26740d26d9641452aa473ed3a09c7b5bc6317334e174a4e4bceb41862933ad67d119a154b8e7980cc5c869a9678798e6d78acc50cae5a65027cd7d91fb168ace674f2cbdcf4345aac4190909d75304149a975eb2a25c3e79e154ca22742f33116d3f2d132689d5d6bf5b93f5471352acfc651cdd156d155a9105d71921a763a17e5d926039d3ec1c316a932b7756c3473aa8378145bc0ab4df3464d498b6bb1f7ba98b96013c7040271317ac7e410b88b52628ad0c9370c96d448c4ddc746fb82e5945a9959fb69ce2e2aac845ce8001995c3357b112658c16d32695d473a7932c92ab908f0acfb8fca960a58bd4ea52e2f34fb4ee7aa9071a34b193dc92db19ba9cebb3eac19651726551a03971cddc700dfa660168ad36541c136c45aa49856b316e243c81896bd60b96a7636f9a)
    (by decide +kernel)

theorem part_2_0_150 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5e0d2ceae03a9add870585d73eb8642b47245ab3ba7714f3e5aae45c607744d29eccb11ab0aad9a1a7178a167355e01f5cdfaae95b5c306ad27b7872decd48aceac4f0fbaaee6e616ad2eb20b57aedcd2e8a172c4ea166e26a816ad58d80f9f8c2d5aa88)
    (by decide +kernel)

theorem part_2_0_151 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_152 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_153 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x453c25e4e6fcee65308037254a671c8970ebb44e21716988106be9177071595584f4f2cf906b8942ea60c279a773dcca5eabc3365b9a104aa1bd3f3a2dc15511d58de0e92d16d285d398af2f5418072356aa777231ad80c46ad52522fd23b54e2d595d8d87dd20b96a4d5c7423ee3d7bcd4dfd32e9e87d5e3d0b7a94b838a195a6ee778ca29986e1919cfbf0d717574313e21aee85c60e2903a9680b4d341962b5583bece0f3ba4da05ab3018337a8b2b0df2856deabc7c9ede58c0bd64aca715a8a0d65413d9587cee0d748164b524b2a7009863105bd28b8942d4a319d87eb13920d1cb52dddd4d96252033928b2a615f82f04ee3f34d05f6baa19ad492da62ca19bba522b2aae459efabcbe6aabe650badd64a2cea89e889b3ab80c59ca2b95e237ea9c965526b8d5cb390064eb0c01985d2d9d41473d2b2b5060cc96a49436c504)
    (by decide +kernel)

end CompactNopert231

end
