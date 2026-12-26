module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 57 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_229 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22432, 16384, 16388, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1b3d0145bbe4dadd4505ee569450a4d2d3055ad24b0c0bdaae6c07436b005b85ed573603a1b5802dc2f6ab884cfb926e760a5f3dc8bb7a282f209d2381828c6c9338710d43279bc83b597817904ef9400348c4e8b503c727737217904edfcec6d4f1ca113a6ace0a3217904ef04146d959ce20a18f3241eb1a0bc82776a36a716ced39a11d6d4d990bc82762218d9fa7195a0486add6750f2082ec1b5130ffa5ce4268df5672c491e20bad0cb4e8baebbb97b17510312001417904effb12dc806bf32db83585ee55d953d07560b25ce8662f631aeaac2f209dec20aa6f564acaca4d440721501b0bc827758bc6ee9d46f22b176c2ae24338d3ad6b94e208f105d61655d33b3f957db1078462a68169df8f2082ef14991d69df27adeae4b604f205d9b83ae6d37f3e9ae8aee17904eb28e2ac4e1aeaced1d3bf2cc59227902ea8ffe17c06eb452f8bab7b575a7904177b00a9bd441c8501adb8a6f923c41746d81d4e41363a257add2becbca23c4174f1650c9690b8088b7d5a4b3247882ecd1969f0d9b5cd546e855c05e413ad62ee8f12f04b115a44c9855217904eb04757b549a0649cf61440d60281219f783da0763c83106562e869e686a16da77a9e43c820bb111d78e71e3398950e7fb666dc85e413ac0d855cb2ce21343054087904174cd904b1eeb55ba739934398519417904eb)
    (by decide +kernel)

theorem part_0_0_230 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22432, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1961d0f5c7772f62ea2262400282f209d)
    (by decide +kernel)

theorem part_0_0_231 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22432, 22464, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2ecd83616e843bf5dfcd817b555e9b72b417a6a862d9ae29a214f2082e8)
    (by decide +kernel)

theorem part_0_0_232 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22432, 22464, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3965d50b4dcc277638357add1bd573a0533417904e8)
    (by decide +kernel)

theorem part_0_0_233 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22432, 22464, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5cd3bbe9a3cb490c4728f3498ead85e413bd59a31b652d3b97217b9558deb0b4b2cf6c93ca634ce7a6ab7904176f24b4db09f2f571d3a4d047882eb18b6261dd53c8ebc25916813c81774a0961cc1aaee9272d4a5d596d2c2f209d61f4aa88f87052469af59e65e4105d6862b19f3a8b70d884c12cebb8b09585e413aadf876f190e228cc369b524bc820bba512ce635774ce4e0d592ac89e40bb972d3a1b36b9ab8e9f27813c81772e5a74366d73571d3e4f027902e8d2a4b1cc356ba33954a3ab5b5417904e8da23a9c7a72746afdbb577973447882edfe74bb0b9bbec739f42c83247882e8bfce97617377d8e73e8590648f105dbfce97617377d8e73e8590648f105d0028dfddf2393465faedbc5732f2082e93c525471a57e9f37ab92d813c81762a5ee5d442b4e662fdb1d5f2f2082eb4155be88b939265aae6cd607eb0aa998f2082e929bf67420dcc70aac3e93514bc820bb151f7aeb139891257bdaeb397904175acb3a7aeef97c5de72388c09e40baa37f77c8e4d197ebb6f15ccbc820babe9d95d5fce54df2472b3cb0ad41bc79041742adf3d72090b55364c0b5ad55a7904174f419a4178d56c4691509a2d4168d3de53bcbc820bb11)
    (by decide +kernel)

end CompactNopert231

end
