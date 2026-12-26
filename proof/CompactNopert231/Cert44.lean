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

theorem part_0_0_153 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨24576, 32768, 16384, 32768, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c261e7d085f18aa38b4c27502f026764cd1695b65a3184ce5a9707b63145a934ab82f134c15541026130f3c2dabd5039967173b308dba6f4855685f31162f55bc38d7747942977719a83a6eda44f723a450baeaf715304619b92ee44cb8189a956a491ece6912be36334895b69fb42ba5183342a4bf34a082e4aaa38975bf7b3b664dcd5150bdca34bf2259a118abaa4c582f515d6a08c26130f3c17bf9c6c1b62733b055e676c2b44345c575c016d54803c14f8a6fd0980f85abee351625ac1d10b8bdc628758204c261e772ca783345eac4cd72ecf9b50b38a5dadbc676527a4ae99717c58ca38ad25753a5ddcc574b6f0e791a76771aeabd4c90c5ea34b00fe37e04def914bd4af8a4a195c7c0962f5717eb6cb9a079482fb95338bcb2b504681a1f0f3b36a8458b54646d3c4258b952d05eae8c28f42c5a676390522ce2a98204c3e1e786916667e9bc786690ab02585f0d10522a866a439e8d8bd3ed28ae167a05e92b9f87ca2d5b22cdaac14ccb9966956010b1b16678e0a0608e541edd137a872c07e7b45a14eb2a89bc2ec8692266a6ee2aa6c9acd2f705d5046130f879e132214cd152b7091bd4a2b495d4204c3e1e7cda763b247215d42f495cff23405731c2caa62b53b08cbb77c20bd2afb5451c5b9866b4baa08d1)
    (by decide +kernel)

theorem part_0_0_154 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2744b89b3b25c4d5018ec0cd0b059d5c6a70a2b12ad4ea464b8b5587d9283e029a1e2d5bd3d7281685c382ceac33c1c9c56755a013180b4)
    (by decide +kernel)

theorem part_0_0_155 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_0_0_156 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 20480, 8192, 16384, 8192, 12288⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18e2cde6169d5d0af08ed0aade6f2bd54b668d3904e917b5b9b4e4551309a1f74da7101d078e2d1075bed9c0d12d13a70a44903e900d3ab28f0f5004dcca2db2cb9c360ed79c409534131a0b4)
    (by decide +kernel)

theorem part_0_0_157 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 16384, 12288, 14336⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xee13544d36750098b2fedb87dc2a070f6902ec93d43185ed54ddadbe65bd352a5eba389ed0baf08e573e0b869db4309ed23b4325d70b8a3bea85ed13a7c92de0546e0827b42eb5aad3570a84b11a85ed13b4b795f0b64341a81ed13a58b7bcc1b4415600aaefa4d1a202b6a7991da054b)
    (by decide +kernel)

theorem part_0_0_158 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 18432, 8192, 12288, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x28f251cd53a6816a84efe22f28ebf5d04d501d1a4897c88e7f0f289aa0bb650ad3233707a6ac74d57b3ce26b140950)
    (by decide +kernel)

theorem part_0_0_159 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 18432, 16384, 24576, 16384, 17408, 12288, 14336, 14336, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x18aba8df29a8491df38f53728e27a82097944da8c0a12a64f70d765fae8f5082ee92cabcb413cce39342edfc33e4ccbb89ed504169e55846476303d6274c)
    (by decide +kernel)

end CompactNopert231

end
