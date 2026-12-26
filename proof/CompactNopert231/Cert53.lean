module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 53 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_210 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22272, 22400, 16384, 16400, 16368, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x79c9224aa6b12deb1e87c3c820bb7075669e724893d63b0e813c81755af1adf215a93597dd96b09790417706e6d93c655154cb3853017904ef28146e211cb9853ad8ed64d3a23c41751ce387a88562801e3288a411e20baa67d9790bed0974b871160cbc820babe2006eb1b3f4e3c3852d017904e90a4e9d285ec40f30f4d5287904176660d0f96ed825ee3a749a04f205d6ae3743317964a891ea8f21e913c81758f799ca5dce82465a03264b15c32cd1fbedcf7b1e418832e61f47a9b9a7b9d1c8b91e20bb34c5c7cb6ecd324fba157017904eb46e0e7ca3ce4b125435897017904ef790aadfd96643a3ad4aed4e9a13c8177d46a5d8f1265b2da6dc4f205d8bdbd5c4ed464c79f4eef2082eb572e594f32712f52110e27902ee7b2d0e99b659598ee0eaa4a7a13c817511a61bb20a82e4a62e453125c91e20bb18f9ca69a9b67d67e16830f2082eb5a0b63cf3b335c68ef4b716c89e40bb5dd0002081d293e28f4e05e4558db38e9a0e91c152a9a03062812de4105dda51f36b735bd898c27902eb556168ced371ae17915d764b1cfb60b6b35d37ba65a1417904ef60c3e34dfcfa03824b85e413ad1d744b1cfb60b6b35dbb578973427902eaabd9741133cb4b4e859e1e4105d23a0cd20bc6abcc23b087e6faacc960726a53925b13c817623984ed45e538e653e398a3722e88f105dec209168c09e3f6d3870bc8274c)
    (by decide +kernel)

theorem part_0_0_211 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22272, 22400, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x15d1d5df25bedcccfbda8cf0ce88f105d)
    (by decide +kernel)

theorem part_0_0_212 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22528, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e35788d5e8c2f12b00e1ff23fd162c79f8a9d11962696e5411a81ddfc9d87cf69041974c799b372c7317351e47027902e89d27a909e155bf4ba4f2095500b1ff53fdb55efe5aae220d0c68ae5fb175def22ae69cf6904194c)
    (by decide +kernel)

theorem part_0_0_213 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22528, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x301cc8f360307fa1fd8554fd23b9604085f2c0b3603f5acaaaf5ed20832dd41d4805d35fcb6abedee3aea0bc82774c30a214f5c7499c7a6e4c923c4175af5b6d665bb4049b41835032f2082e91009ffbfe513ffafb0a8616191806b9aad4f69041962fd72ac88f20954f01cc8f372c8cf9fc9b5acb6641541d21572c2f209deb028dfb32fc75461b2da69a1427902e96701cc8f374c1b7928da2d04cd4dae0506d05e413ac9f36a90aef6d3272b49879041762fd72aca8f20954d5bf0ede12d7c00586d32a3979041748)
    (by decide +kernel)

theorem part_0_0_214 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22464, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d066905e35567d3b40f5963e62692a30f2082ec)
    (by decide +kernel)

theorem part_0_0_215 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22400, 22464, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3001136235679d29521d4a76a3aac8f105dda85aa3435ab8d3812737f427417904e9)
    (by decide +kernel)

end CompactNopert231

end
