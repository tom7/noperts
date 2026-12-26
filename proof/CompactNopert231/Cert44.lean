module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 44 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_151 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c261e7d085f18aa38b4c27502f026764cd1695b65a3184ce5a9707b63145a934ab82f134c15541026130f3c3548bbf21866e2bb308dba6f4855685f31162f55bc38d7747942977719a83a6eda44f723a450baeaf715304619b92ec57ba459b95a9247b39a44af8d8cd2256da7ed0ae9460cd0a92f4da820cd2aa8e25d6fdeced9937354542f728d2fc89668462aea93160bd4575a8230984c3cee774f2678b92f56d055e676c2b44345c575c016d54803c14f8a6fd0980f85abee351625ac1d10b8bdc628758204c261e772ca783345eac4cd72ecf9b50b38a5dadbc676527a4ae99717c58ca38ad25753a5ddcc574b6f0e791a76771aeabd4c90c5ea34b00fe37e04def914bd4af8a4a195c7c0962f5717eb6cb9a079482fb95338bcb2b50468261f0f3b36a8458b54646d3c4258b952d05eae8c28f42c5a676390522ce2a98204c3e1e786916667e9bc786690ab02585f0d10522a866a439e8d8bd3ed28ae167a05e92b9f87ca2d5322cdcac0d4741a66556010b1b16678e0a0608e541edd137a872c07e7b45a14eb2a89bc2ec8692266a6ee2aa6c9acd2f705d5046130f879e016c9a29d4d172b7091bd4a2b495d420443e1e7cda763b247215d42f495cff23405731c2caa62b53b08cbc97220bd4afb5451c5b9866b4baa08d1)
    (by decide +kernel)

theorem part_0_0_152 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x9d12e26cec971354063b03342c167570a9b28ac2ab53a9192e2d561f64a0f80a6878b56f4f5ca016c137482ceac33c1c9c56755a011180b4)
    (by decide +kernel)

theorem part_0_0_153 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_0_0_154 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18e2cde6169d5d0af08ed0aade6f2bd54b668d3904e917b5b9b4e4551309a1f74da7101d078e2d1075bed9c0d12d13a70a44903e900d3ab28f0f5004dcca2db2cb9c360ed79c409534131a0b4)
    (by decide +kernel)

theorem part_0_0_155 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7709aa269ba33760c26ce74a89ee0bb536c1ec62cd902b5e30ba6ad6320bdaa9c2395cf82e1a76d0c27b48ed0c975c2e28efaa17b44e9f24b78151b8209ed0bad6ab4d5c2a12c46a17b44ed2de57c2d90d06a07b44e962def306d1055802abbe9346880ae6d25d1ada154b)
    (by decide +kernel)

theorem part_0_0_156 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 12288, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x28f251cd53a6816a84efe22f28ebf5d04d501d1a4897c88e7f0f289aa0bb650ad3233707a6ac74d57b3ce26b140950)
    (by decide +kernel)

theorem part_0_0_157 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 18432, 16384, 24576, 16384, 17408, 12288, 14336, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18aba8df29a8491df38f53728e27a82097944da8c0a12a64f70d765fae8f5082ee92cabcb413cce39342edfc33e4ccbb89ed504169e55846476303d6274c)
    (by decide +kernel)

end CompactNopert231

end
