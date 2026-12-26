module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 51 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_197 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22016, 22144, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xac349e9a350bc8ad61a4f4d1a85e45655d2fb647902aff00e1966a4cf1d1613c81752cfa56716344cab7e3d8a1e4105d2da2d04cd70317f07a539aa66e9e4105d0a7f77802c848a9ef74ef2082e8ec27983c6b326db399723c4176663afdcd494a5d2d60bc8275aa854de96250bc8ab09f50352c259362cfdac20d49d4d71e4105de2625b7b535bd898c27902eccc75fb9a929c5594c27902eb45e9a35bab55e40aba605d8ec0de95b92d09d6eacb9b617904eacc0db775c5a864f706ab95244f205d23b09e61aeee75b6ce65c4f205d9eb15be9ab769d1c1bc8d80bc8275a)
    (by decide +kernel)

theorem part_0_0_198 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22144, 22272, 16384, 16400, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3fdb7f76fc01a21e00a9f8c6491be4254e657d90be8e873da41065)
    (by decide +kernel)

theorem part_0_0_199 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22144, 22272, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d61ce6a6770fa18dd694a690bc8277ae4c98352f33c3d35cc7017904e8)
    (by decide +kernel)

theorem part_0_0_200 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22144, 22272, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1424aa6f32914e1791564332a58e0701286770ea165e4105d55f5b90f672c59eab477904174f0c3ab9a8eb9cac3656acd3247882e8c025236e4a3c7964e954c05e413b3d445f1a30a80e9bd15c2f209d69ec98acb2d267902aaffb0d5c4eb647e30da6d492f2082ea9fdde00b2122a7bdd3bc820ba7d8f9ad304f38d4bb05e413b3b0e7c7dc256b767311e20bad1)
    (by decide +kernel)

theorem part_0_0_201 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22144, 22272, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa40ed3eef97c5e02f22b38342d5e72489405e457c0a154700b2d71fd46d6a0ddfe763827902ef850aae04feb8b4eed3ef1ceea23c4174b1b3f4e34b5cd6d1bfcfe1e4105d8b3e9da040c516aeb7d5e87904175a931d2d879db170bc8ab40f05340444939494b8d72b7ccdbf1e4105dec1a8169bf9f406f4570bc8275a63ccd2a5f38d7004a3678c2ea0fb790417419c696b5bb3988f0aac779ab4c2720e02948cf385541b6f2082eaa43d43c971582f22be4854e13338cd147cb8a9d485e413ab175f6a0ced299cb9f015ecbc820ba34cea49baba5139c521c2f209d9b4abe4ae54b7b13188f105d688e295e508b6e9fdbd5c96c11e20bb3a0cd20bc6aae1f86b6021c932d0840c27d4054af1e4105d8d3ee5e5dcd8ecf20557a928968c1a077902aec24b3a09a3a4b3b755fcbd247882eafea5211b20c3363d1bbc820bb300857db9695245a3b57f017904eb4f64c56596933c8157ce1570b3717443d38939017904ea350a9bd346a17915d1969d4dcb14c144eb5d405e413adeccc48dcfb8ab299e4105d8beecf58946d99fcc468f50cbc820ba157dbc0180a57e6e33c820bad7103ab9ad65cf393636bcd5227902e91d84b2e7ed86edb6732e47882ec5f60033ce4e352b371544823c41759)
    (by decide +kernel)

theorem part_0_0_202 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20096, 22144, 22272, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x520769f64e5a95047855)
    (by decide +kernel)

end CompactNopert231

end
