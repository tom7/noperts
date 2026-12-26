module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 9 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_22 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 16384, 24576, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x987c3c131387893da70a11e8d69bb1a2b43ac93d0352ad53bd0f0ac8acb9c50695c69dd07806056900869d336bb9bc456839a55110d0c04e2b50a8040d7f0b8a0eed39e4e1c969553f6c25c52a81c88817a71a296781474ca2b75f62e8515a5550f408ec9c6ebb09b53bf0e01fcacb945281dacec7c720ea7ee98ad50d4153714801485dcc3d8c502e39cb98290015e514a5c58940ed4f242f6615ce2b48ddb62df985538ad2775a93331af6c4714a0ee7536b1dd236515a46ec4b515147920c0a57604514c69c60b94d1da92023655e2ad6de6257dcd2820f29f489a275428451a7c58e7a45691bb0221ac34e2475119aba7ad15a4e39548ab8c833c18a947cce933c52a755f3708a6275626e204c3e1e8bd9d933c5aacba044d89d5508b4e6a71184c3e1e3b5d2cc50f14a9c5720bfaa485a3f57b3c0c01bb0bb62938e56e204c3e1e804c65652369cc2766f3321352aa711a)
    (by decide +kernel)

theorem part_0_0_23 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x984c3c2d5539caa658a4ed7e365687ca33c52aa4072eeb5d8921e2943b172be30f0bb63c52972c9c659040893138dd4dc40984c3cc41ff42e883391dacf65b6c1e253db7f9000c0aeba6c52730ed1df959f2e8156d4d269dd6e23)
    (by decide +kernel)

theorem part_0_0_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨0, 8192, 24576, 32768, 8192, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26130f04c2e1e7d9c1a77595d014928addc31929ad22b32a943655d378547e8a3a7842aac20d7132466abe98ce4b496af9bf33d5bad4df812db1364ca2b763f2cb907bcbe490d7ca5b090a69cc5cefd89c60b49ad664d4c6f0f15cd62c3eb28ad0695ae3a37b29c2b83217d102d73c9f818f2a0f53a6d38457abd7a94e2b4a0dab4cdb66a718ccb141dd67c35af077e31a05a454c05fef7f4a2de7119ad27355dce73523bc0ae6c4e68ac0ab855bbee1a74cbb8853aa2fb757c4a2b4a252d7c928a6f71c95c9c74c9ea7457e9ccd327aa87bf9315cb3caaa73264f53bca179a725915d569c7392d0a8395c35a1a496955bc714a33f3af2c2f60c568751a8327cb3b484809575793d2574d18a2a26a85ea4834c5ea832c4c9317aa6615f0ce2b4aa449edf2617cbd24b525d6abb4ea6992d544bd3c8f38a992d5721b2a8b91a8b12515a5d29da576de7e48d532181d8d5ba9ccd315aa66d2f96e81ebaeada515a5d8c03d9a122b4aa1a2be996291315aa957e4f6c4eb44c56775a8e204c261e0985c3cfdb8cc28c698986ea3f5385c1729966aadaca2930e5827e9f5d8e7a1a511ba1482391e9e4ce071471825d8b2f412cecfd10f70b90c183ec01c869aec1aa04f16c75728c1261d5c001d92ad685df28a2350c872f8da95dace8c620013058f528b5693db1587db1b84dc878b52eb4e23)
    (by decide +kernel)

theorem part_0_0_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x98cc3ccf520e6988d54ee2e3a4988c2ea65e82775882b7601d556c5691caaf11ee6d4678a40ea65c9e91e2954ce7bb1443c5aab1026330f0adc7b99e2d54399acd43c9b139852b3abb058b4b5a362733aa39748c8d169dd423)
    (by decide +kernel)

end CompactNopert231

end
