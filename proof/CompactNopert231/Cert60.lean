module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 60 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_245 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20064, 20096, 22336, 22400, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7180d1a2357b42acc7f2203a8efea6366bc6177dd93888f67d5daf0ab8c806f9bcc514c05ed5627db20bdaab93392a9ccc53bda1571a99f754dcec0cbd7274a649509e40bab86205e0efe7fc05ed55844e2da3bebb2f46bed455b5e15685c33cccc69b4168a0bdaaacee89670a63603bcc4746541a79041756e30eab9234b5eecf3a61ba0abad85e413a5caf527882abe2c6167b35bb8537507b5c303417904ec440)
    (by decide +kernel)

theorem part_0_0_246 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22336, 22400, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x150a5f39211e157a0ea7be57c019ffaffb706555253ee64a3248a704f69032b)
    (by decide +kernel)

theorem part_0_0_247 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22400, 16400, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x53b2fe1bda156e8716ff754009ffeffe7c8c4c212cf9f884420b04f690328)
    (by decide +kernel)

theorem part_0_0_248 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22528, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1a1c0e9e9fa0df22a15ded105d)
    (by decide +kernel)

theorem part_0_0_249 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22528, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3de859cd0d12b80e6479af3a7b335dd561e80b919119afa7b55f0ecfab138f69041959)
    (by decide +kernel)

theorem part_0_0_250 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22464, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4fd14e00f73f304beb0f41f2d7882edc14707443b1be0c253cec87442db5e20bb507f10de157af2064e67f09a09b7b1a61913c81758b4aa0d9b4f5a30681de4105d300)
    (by decide +kernel)

theorem part_0_0_251 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22400, 22464, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x55a25cbd745b533d0566f477f23ee302f689dc07323cd5c716c24c658dd998ea343c820bad56f46e514d8309d83d56a8979041748)
    (by decide +kernel)

theorem part_0_0_252 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22400, 22432, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x790263b7550bc8ae2ac4e1aeaced1d3bf2cc59227902ea8ffe17c06eb452f8bab7b575a7904177b00a9bd441c8501adb8a6f923c41746d81d4e41363a257add2becbca23c4174f1650c9690b8088b7d5a4b3247882ecd1969f0d9b5cd546e855c05e413ad7ac55243cb64dcd8b6cda08f105d98bba3c4bc12c4569132615485e413aac79771118d51b0bfebf56cbc820baf293c4d36ce14bd63d0f879041776d8ea720d26fa4f64d2e895ed05e413a99594a4a1dc8a06b5ca710f2082e83f20041d7bb7ad211805c80bc82763134b5137b6cf8d1c04fe1e4105d693fe2c4397c117b72b5de4105d85297f7de63934e6aae7c057b2f2082eb)
    (by decide +kernel)

end CompactNopert231

end
