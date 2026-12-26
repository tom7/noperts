module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 219 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨0, 16384, 16384, 32768, 16384, 32768, 0, 16384, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c26330f2f4e3399e295b858ce131d878263b0f74a88fb8fb4b26b149c4fb7df2098ec3ce15db6538357671298d28a5fed5388f738edb26a8d91cceb2a24f8eca33c52bb7b666387779bff24cfba35b0f707c3a912fdcb2998b128b52735fc0066d5673636946bfc9f36e66318da95fa1b384b88ef15cd9456a5fe5b4584d298915a97fa3e2bdce962cc8a26515bb23bce2c498ad55d1f379d47da745a399e7f72dc158793ca2b44b0a25c05d86446c82abae2954cb9c22c56b7e5d1dedabb3d7728b6c313496833a655e91a5155152f9c3b96f22c47dc51adaf51ab4650498b695eca39e85899590a70e2345c384c661e098dc3c47b8cf7e94e42c5c77bdf8ceeece8a2d61cbb84d53bcd0e5c964d4bfde4bcd030b8d347deda5ac6e99346ffbb199241e9ce0cb11aaddab7c7ded062c9cb7c31926b718c6d2aae3849f6213dea6eb18514da57be88ce238aa89a575e9203d5a5189eeea304c6e1e72ae11b4abf25f387ba5b73df742a2734aff7df26173799bb3139a57fc1b429c470e20475042b973df84863c5a57be5ab383be2a7deec6a162e3bae337b5269caac4e1f3973269cabb936da66c9a51aa92b7c0c713061b4aac2e2345c4)
    (by decide +kernel)

theorem part_2_2_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7098cc3ce5b2b5eca16daef8955fdf4e1c51798afbc5dfcb47a71795570a170ea42f67750d48cd657bb34efe2f4538acaab84e23ba7d8ad1ed0ad131795fe6a304c7e1e0cafbd2ef66a162f53ae18a5f78f955512afecd9b5dc68d4e2afd267ce60c17055e2a984505c8c12772c9063248af5e98cd0d47861adfd37cbdf46d0c5cd518bab8dc284b87098ec3cd24b78b8525e519c941cd1a5b6e89a33b575c89b444a0ae4722e5a8c5b47bb8ed6e3d9b1a73162e53ee867345c468b87098cc3ce67beb49215a75d968cbec06dba15ed55c5acebd9bb5e2ad7238e62865711170fbce9938e154ef6bdb49e2881734eeb64af6aa2e06e39dc4ae6eaba69439a7286549816f90f45b42ac2e1c388e131f8796bb9cea6bb1eee65faef18b17b4d3fa156dbad693898aa93bf6afa29ba262bfe8d923c8099f3dd2ee531a2e2bfd57ca3dbd1bd98bad0b1719fe76d1270131d87bb57530dc60aee3ca170ef16bd6f55ce3bec302d66cd8aca19fe1ce70ee131f879b9e58a7aad6f59de07801a2d59832a098fc3cce2c66aa4ad3057fab97c651e848982bf8368e1c264c2e2345c4)
    (by decide +kernel)

theorem part_2_2_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
