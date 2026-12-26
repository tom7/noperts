module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 65 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_275 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22528, 23040, 16384, 16512, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x38c20f8c2f1aafe45f8a3c96687f80527e5a6e66bcd2f59b7258dd987dcf6906197110bcdc442f360e6fc67cfae5f8155ed3773a41824c33d3054731ed20832e159d1a2eae1b8cc86399d17c89d91e30ba22a83f886f0aacafe6052f5b1b56af20c2e8be20dd5d75678516f1e588242f689dcadf8d81686542a7269792e44f685d86b6c9378c2ac0f5fc2fcc560f946e185795e253fd938f1363a2ee77595bfc7b483106d9517a9313c2abbdb17904aa8440cefe63f52a3a7f0b7c20ab0aa2d8eebb3eef15c76bda418659b0f16e102f1abd742ba47cc8797f4ac884cfd381617906eccfbd49bc4155ded8bc8255436876290b698ca8dd2ae17906e810e5b9ecd0ddb32bc830ba14)
    (by decide +kernel)

theorem part_0_0_276 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22528, 22784, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3424c8f36086fde7e3a46b86914e2afaede9b4c84cc1d2bf1ed20c32f4f191dbd18073fe5fe8e1ea91ca1dffcfff7fe3ae66f91b7c1bda4106d679292a6f29c5696cf20c2ecd1d2f34dfcfb85e4564099fdafe058b75aad3639a561c4098d59c9a68e3da418656833967ce48f2055824fddf8aaaf4b72c3bb01060c075c557a7b4820cb00c7fd3fd9773badadf96719a03536965ee279b8f69041943a31b7b5ebddd8e1aa4a61e4105d13474bcd37f3ee179158a0227fbdfe36c56d6c9a6de437fb6dcb4e6db342f11bb7aeca5c2d7b483106d81abf95fa6bb1de1d7288c2cc11ceb2cb20b471c7b4820cb015dfea3fb763e3997e9722d0973a99cbd565346814b8d796dca4d94e7b483106d5af36ca8c78375998ea343c820ba44676c3b2fb331f466f5765d037902efb0a3d0339ed6f4f623c6174fe8009afedd69e3250385e41ba02e11a2a2e8774bf41ee8fdc83140c31ed105db27323cd80cff5fdb35c57444a3ab52f2dfab14aea7b4830cae028ff67f7ab67c216ec338b70cff4cb7c7bd1ab1ed2083290a7f97a66c348cb9348ef20c2e89e92dd66279154f4c785b31ac30157b7e4d017906e8)
    (by decide +kernel)

theorem part_0_0_277 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22784, 23040, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x684991e6bdc4f71b6f69746d4b0fb0bc8a18a67ecf6612d4156bda418658d7a7758833671b48acce8ecdccaca525c74f93c0de40bbca0a92583adaaa6daf2f80bc8374adddaa373376ccaf20c2ec0f0fbbad341bc8aad09323cde21d4064cca5526d9670bc83758)
    (by decide +kernel)

theorem part_0_0_278 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 22528, 23040, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100d13877f5305e45601a270efea60bc8ae984d911187d35744ac5b83a5a0bc8377d8d5ea1b4b6f626311e30bb17132ad9dd90a1b4b60bc8375c0344e1dfd4c179154173e6547855d9867310a1a5e4185d4c70ca40ce7b0b5059e4185d65059f650f55acc67622870f20c2ea3c8c86aa66cf1d1679061748c095b327519dcd8cc478c2ec4bb75428baaa3c4c99e4185d7135fb792a2b3c81555ed936d273d86b6e6e95fa5e53c830bba4b1d592dd340bc8375a5308c816a9194ccc6d161e4185d2b5d16618a3625f9c80ef20c2e833e9c0c57617edaccf20c2ec4cdd48bd1f4b479061759)
    (by decide +kernel)

end CompactNopert231

end
