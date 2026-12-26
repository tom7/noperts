module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 79 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_351 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22576, 22592, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7ab64d85adb9ba1a2576a0ded881736c79de9c6e9c24cec6f205deba5417127a6c72ddbc57396f4478c2e8060ff0f98dcaf578ba6fd5e4bc830bba126479bb515087b4580cfca4b6d2b485e41bac8)
    (by decide +kernel)

theorem part_0_0_352 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20008, 22576, 22592, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1184f18007374564444989bc7282f20dd567f18b7e35162fb623aeb553a3b7906177d58a459a9421b66889516871502c8f185d0a5c0ba92cd59936ecb328790617630f4f521ba80c4d6b94e21e4185d6a01a270efea60bc8aad8728d8e1e5b2f581a12d7e20f5bc830baaf6ee0db14da0c6fb479e66d0878bc79061747ab14c33632fe39d18a8236bd0fd85e41ba0eb8dbcb97e9d8f3a99de4185d8b8b279205f2f88a9bcae65b91bc81759)
    (by decide +kernel)

theorem part_0_0_353 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20008, 20016, 22576, 22592, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x183c01af37eca0eb217b55e6da8d7cc3c937596bc2ac31cc69b764c17b5567e60f281ca926f2cfb95fd3dc577e3c830bb7868006825c3ece9258605ed553a5f86bc71d813636d367265d3c830ba7c48001b3d83f536a710c5c6133ac2f209d543efeec14e6b86f988e8da854f2082e9c0127639a3a5e0161dcf8e242f20dd80ffe8d65a4755b33467985a83d3c830ba78b37ad97827c8edb3771982f68c52b2818a48e451bab9d31ce1ec41d3b417906eb05d5b5451fb52a8e982a025ba790617730a3a6f6ddebb4b8616e8659505e41baacf91701aac65b275daa744bc830ba559bc6edfcd4d8c2d8cebad50e8ade4185d2acfc75c0354c62d91d7b547469e4185d00fdedc70a69d8751965d8f28d53c830bb19594a49114a596dd96650f20c2eb58885e6ad7e59640f4330b0684abea0da79061755e7b9ad94dad8e6d28f32d00f0ade4185d2b5ee5358e8f30cbdb04212abee839c79061747419a4178d568527302a01d13d40d5d1b6ea8d3c830bb08)
    (by decide +kernel)

theorem part_0_0_354 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22576, 22592, 16386, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3110bcd9044fe7102f22ac7ce53582efd8366d53487906175c)
    (by decide +kernel)

theorem part_0_0_355 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22560, 22592, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18301b0e0ca3ae17b55c372b94cafbc76bc2ae7407436b005b85ed575603c5ad7401c2f6abbcb5da01bd86eb12d7855c442f371a28fbd74af7b5cb517c6bc2aeac07935ae80385ed57068035e6fd941d642f6ab7844001a07a96f317c525ad78552affb6db0308da4f6b23cb54a29e4105d57fdb6d81846d27b591e5aa514f2082e9216cbc92b181e2996f5ff428d7e908b8f20c2eb585b937385593b3be2b990c349b8a97cb71994ea24d6f3c831065074c0dee551b2ed3267d361be8fcac2f209d8ca65149212dd1f2dad99324bc820bae546278c2f12ad23920e0f0e48fed9ba54c719b74c96d7882ec008)
    (by decide +kernel)

theorem part_0_0_356 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22560, 22592, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5dcf4e288f6855ab72dbb6abc652156003e4841417b46ee22179abcfdb8d6896feed4e9734a6f813d1c7906176944179ace59f3923c8157402d0ea6a6ee9d5c4a925191bc8175c300)
    (by decide +kernel)

end CompactNopert231

end
