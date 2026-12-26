module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 286 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98bc3c131787b5deed508ab2818bd6ece89713604c661edaa0c46d1cc245460bcecdb8a86b2f603d59c59f6c0008b2cefd1deac1aa7e3700020a9b8259ae4d614a0833bd744ef2229c4f062f729262fad65832f2afd6d40ebfea862b51a5c5e1600f66abc694d880305a9c580c56a34a6157ba7e402162e55ff297b9ae215764fe25c42ae035b4bdb53cbb3bd5b2baa8385ab30a52a2f8b1744aaf69b71bd1da28cd169ddf46d1b84c761ef1b0c82d5aee17c131d87a6c391d910c31519dbada5c73272c0238ef7e370d0de7cbf231018b5462deeee76cf38458b556eb6a616f41454bb036a56e837c6f7c744d7831795e6895d078b566106d7164cf475395aed53b7aef130a2d59a594eb2d0ec8e1eea8a2d5bbbc6190a2b564a2771f75f5b689551585f6e6cd2098ec3de8ec0e616a977f6c991c4b8f0aa05a757eefb2b8390f746a816aceeed5024208169d569dc9a694e7b24817b56fb31f348ecade815a55692ba53902f62b47356f537a46c0111bd7093a536bab2162922953444)
    (by decide +kernel)

theorem part_2_3_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x32b8734d72e8817b8cefa1f55b4c077f1303896c046bfe8b85ed59a5f633826330f77cbb0b5532656a16accea30262f0f381c3c3a35d539c1c6a64531bb5661065df471a1df662a142d589d8a3e5ceac189aa5d9efbb5fd1cc4d52fc77c0263b0f2fe72cec61cdd4b43d1e43d1bae2d48a5508f4858830a84afcdf5acc0d94ed6d40a16ad4ef12566e62951a1bb2452c4175e516ce1062b53a6cc6b430f220816ad4eb94e324bcbc23585c9ec28c03862d5a652d1c426c1a8615bb58c0eabf86a1856f723077a6d57587314543759b5712e57628b8a42eb284)
    (by decide +kernel)

theorem part_2_3_121 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_122 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_123 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130f879d26f27c42976367555a5c10b17a5e97369e4d764692a34e60b5f4d826170f60b3d6ccc3e9caebf5a85ed59a54e31324e1b8c153e1b04c4e1e73945e9d9a7c70628c66778137ae9977c5a6286d4ff8cc20b4ea84c4e1eed95c4033449473cc66ac2ea705b9c1d985ab4bbafbf86a25b42aae5875830b969775f7ccb9c985ab553859f4830ad4a7db1aba9e6ca73c4607acd942d5a852af7972730b56a779f733b94185ab571c64c17808f9b55b52174a6213d1721bca14ba68d45ec67065f977339c4b5cd2728a18b8a37984c2e1e9c5249ed377a3a250baaee35a45a4c31719ae4be7026270f6b931d2502edfac475a862f3165db2d5832c5eab4131387b7197a8d710ab69b23facaca803b964e768bc76b018b96694a945b0d0aa49c553d4fb58765704345aa7d1f4634c8ba8b43b42974f9d88ce74616ad5ce39c82d5aad199e44d3854eebec575d835b42aeac22d985ab55a11a)
    (by decide +kernel)

end CompactNopert231

end
