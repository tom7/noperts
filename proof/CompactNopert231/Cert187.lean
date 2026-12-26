module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 187 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_136 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3e9aeb0e49a4aa9d36cd176f68c14ceea864f49656ee21495ed7a3c57031ab7b52ac7614ded486d2dd43b6ea870160cd01211cf6e29b925952f153ea102b90f85ce2be691065743f75b904f4aa8999e449985573f953e8dc512b36e301695ce2cb4bc4bf4e5aee4946194262c1651c65ab497d4a2d27a048200913dc9781f3ee2e0a407476069550274c74a6793613dc9286d91aacd4ce1066958078b4e1abacec2aa5725578815fa6632cdc9762cfba3ab758cbca59b92ec719b6730a92a9725f107b176205ea2bac979871f9286dd52cdc9766e337d1bca1559fd35b4eee0997924aaae29e3d9ad35e496ed34942ec40ed8b736ef727813e6b9614dc92cd23a73883d0c302dbd4a97144f43b6077b5a17f12fbd968193d259a798cd0)
    (by decide +kernel)

theorem part_2_0_137 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_138 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_139 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x302c1a39337bd6a07a42ebb3622e4c2aa71559b8d031949b5726a7ba0d95392412a69cc0f7a7d55834ce050ce4a4ca9b27d68f33ead93d15148c32c723ff96617a5296be66670f8499a82eb46a72a6c5dcf549028cf7cce9a069c5e9282d5ed7b9584754f658ca9c42ea1d2c5ad695af19533081d8e1ede8cf60635b0284f80d19ad4595c9eef118269ea58c9497622e9bea106173f2c8faca2a49656f76baf34280bab47b64a73a794d4904b1068a49ecec8f27c9654461751e1659764d52885d691b0ba123768e9ebd188024138a9d28a4d271764d51185d4493d4c2d57a0e2a4ba646c69a6adde0bfc01219a949235e7adfb543f94ae2b494d490caeaf8d0619a95697ab35a0b2b81c7ac6f3a943352460b4c6850d3cd96e61766a16ad2eb948ea43b7ec8534d15f4305ed5a651074b8c9bdce40ad4375f1b435185ab562331aca2ac9ec50bda97445748a0fc75502f6a9a9913a16e4c598942f5262667069c38e57040bd2ab13a8415a55268fa527bdeb2461547273c962ec6dd4302a1b94634656185ed4bae33ab0617a9484b8c7338417a9406ba55e8e23452c2a9684)
    (by decide +kernel)

theorem part_2_0_140 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2f6a17232680787bd09bf0f6082e94dd24d58558d6ce59482f6a5d6e739ba89af389d89fa5630bda94bb66130a0b2d255cf30b46ab4cb9adacc0c526285ec13a95ce105ec55be5f917741e6013493daa54e98040a332680bdcd60ed574b199423da25633697eb3480ca81d60bd8274f23eed182002fcb18144f628329611795c22bea05ec53acafc9b99aeb3a016672ce202f6a5d6e73bc02f8bd80356610682d572502734e394e169cd86f78934615584c402c9d76d58c4f6292cd8ba3fa42d6985ed1bad0)
    (by decide +kernel)

end CompactNopert231

end
