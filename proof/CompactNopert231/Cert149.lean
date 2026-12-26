module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 149 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_2_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261f0f3c9d787d95b50f16a1b676ad04658e7c74e42c5c7758b9f94cb13aa9acc7d091e2d2bad21840c534bea29e2d2baa07dc1d27f16858b4eec320fa0bad98cf16a5c64339d65dd1bddaf17a9419c9078b4aea256bc99e2855410261f0f37e8ac195ee54dec31d22b2a859c5cea36a8a7e5539c4e575234b6d1962f4dd8f9c57cfea746fcd5af68a4e576e99b28acaa3a5cc46130f8793b9c23c52aa059dbe2878a55d775948bb38a4e37542f76c8f152ae4dd1433ed544c4e375d6737b281976354c4e174410261f0f04c361e9d4a65f9b38ad2574daa29f954c717a5b6eb9135be2dbc1962f4b6ccd8f8cb9f37ade99673b22f098bc2dbf12f27267dc28ad2a3e5cf2ed945e951c9b30988c3c4645bbc2262355e89d24cc2a375ce211a)
    (by decide +kernel)

theorem part_0_2_52 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 2 ⟨24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1309879e0432789ca985653c5a56bdbab45a2d5423c5ac753e0de4d481caac07e72e536210f0695d2e03f3796a1bece52c5a7760f8bb4994169169caea9040984c3ce130b87a2a8da9e98cb372dd7b64155dd952162e5bb0d256160a0621cb38aa55999162755267926cf3635c5a574bce922c56973b64e08c26130f3d9e26478b12776d25cdf86245a74dea8c609c497043c5aaff4eee72842f24b141cced5cda33f21c5683ba9d83a3d9e63f02cd868a4e37541026130f384c2e1e04bab9ebd3345657456efd8d115aa83ea96b4b0324f3c86ef46d384009c73669317ac717121dc8bdbb22c569765d3cda8c717a52e56c5dc766dd4e4b8f89931785ae765e69c11a0987c3cf389da6bd7270ed57450f16a1d8204c3e1e70989c3c5f9d915c754f52061b820c9c52c5c77549b17ad4459b4ee8d108cc88589d4ec6326230987c3cf0d23b4ce9347a072323c5a5760f2098cf062ae08130f879c26270f153cc478a159eb31c67149d5454949162b53d9b3d4135d5b1a6715b9d87c988d1)
    (by decide +kernel)

theorem part_0_3_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 3 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c061e)
    (by decide +kernel)

theorem part_1_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 0 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 1 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_1_1_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 1 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 1 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_1_2_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 2 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 1 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_1_3_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 1) (.c5 1) regions 3 ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩ :=
  covered_chart hV 1 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
