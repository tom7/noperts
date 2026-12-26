module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 152 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_7 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26330f3573e1b73d13b2a59b44eb2bf2f3038d7e9a741b8dcd2bb212d19c68afed95ef6ee3906e9c7921eb56b759c8baba030dcd292571c384e0075c75ceb2c1850b9a2750f96b3046384bff366bca23bc134bbb87565a849b4bddc2da9ca8d6e69c8295c7e868aa14ee6aa9ab9bef81d5a312ad337ef1a9cc1b73ac673da27f936b1c7b14989ed55472e5cb870e26d4ae736172ce2896efe3334f1bd8c05eeb8a064e4966eda336c807d32c9caaf383a9964e55cab5c5acd4b3ae8b123b6d63c3b64728e567069d7e8711594b2735d72e1b940ea6571a8bedbd2401b952967273ae270d2953a937da11a8da92bae511738d440cd2a9a9f07678c8dfb3094bd60b3185d4dc44e1c34da3e30bfb3e761373a66f0bde66738617747eca31b52175c905cd00a38a605a1cd40206f485d69c469cb8)
    (by decide +kernel)

theorem part_2_0_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98cc3dca8eae71595570a572657ec9c0b863744a2f757db668d125aafa8c64b4aad2f6cc2daf4a5232315d4fb74733452ab6dda47dead722e5133ae1cd66aaab24195643d5fb1b4f30eaca2b43a937d55aa4d864496aabf750948bdab1447fdd1e2be74d5a96da84ca2b41ed4d472e5c3872e1b67e94d48c8cbf71f2ddae1abfc4ed4b8634a287ffb8cdb21ea09eccd3935d98bbb4a6a44e655ca5f59f973be3544a277577a85eca52885944eec69cb87117a87b8e44c46bb8b65e8def34c86ab035dbafb9ad230bad3970ae3b9ef35632defa3aa98b4c3955cc323c52a99ee71e68772556327507db954438d55c17695b28a4e5b543f3bed61b70e654f15a5d4ba86702253c92abd6ec5d9acc11a9389dab5d5a4bfe82356713ad9969876c5d8869344eb88e1c72d3872e5c469cb8)
    (by decide +kernel)

theorem part_2_0_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1dd71f5e8b5b26b1ad601d31715d2d1733d66fbb6f50ca8bcaeb383cd9efc773f8d2c2cfdc578d382cdee4cb189ad20bcaab70755bb54e692ab1c64ab33cd12dac8c611ab9251065748dffa3aa7c62d0bb340693d450cad387768d956b902a4aacfe9909e9551738b6730bd2b8a5c8f37a4c33b864cc2ab2e23b85eb7b2556c50b2799d7087a8f9c26af895543dc1a199bd7695117a9d87d84d4d392c8f2ae262baa6534c4b8a88ad5817ae46ddecd42c968749bc62a70af76a9cf8e29d9728bd12c4e1ceafeca2b2aae68ce12ceb678774e52f28f8f27a5059753f2e355564b42ae225c3bba7d76499c55376b97f51714aadd1fb8ead298808bd4eb6d553adaca62bc494f1f133e4d8e4cca2a4a2790a5e69f65e24c46ab63a3d1a6235e46f94704971184c602c8b8)
    (by decide +kernel)

end CompactNopert231

end
