module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 96 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_463 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 18432, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20a6999d3fea8d58c2ed060f699c40a51005f52d0ad0aea97413a86bd47186d7b085e6c03cac85eb3abbd215735258df7d42f52b53af22d4e2f6b2bd420ba18a3db9130bdaad7ec51320bdab74d27c0a03a7b25fc34ad66a692559ed5a861b657459de7d77b250b543740d4830bcd9cc995900733d464adb02f5ee506c5ee910f62c6105b465a728baaada6b59ed185ddc77c5af185d70dd4b22ecdc7d1af185d78ad79b1cf8fce17a95e2a138493a520dea03a694e9a5f02a75e50bdaa75d0e5713ea075caaa7a42e8beca027d30186f0aba4e3f3959d301e155d15f7a47ac560501781587aae240c008763aa82f62b21ed89942a3e4b81bd8ab99b34c0502f62acc4480f360da1fec478c0ac6c7a6f30442b9c32ac32f897a7a86076275e08de302bcaf2c7138ce0b28ded03b9a20a8d02ca84de0dfdfcd16645ded50dd70a9f4209b2379bd166e1922f2ced587b54204ace3e5e5c8ecbb84766151435b7439f97b9d35ea106570231b50caf1703f1285ed3bb9b32cce0703cfdce3c3ad6285ed5a856d4dbd1ba5eafd2ae52289ed506501a)
    (by decide +kernel)

theorem part_0_0_464 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 18432, 12288, 16384, 17408, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf57fe97a050bd4ac9a544c3c985ea3bbf8a5fd54e6f0e17a95c335e294595236230186b6690fe81bd8a04a683ce1013b559035b7a30d98f58c32c3a58009c3bded007446c9ab8aa21e6ac487b147186d4d1c26f203589df84c62a4fab15af5a861b72fec5e7bb9e817b54ecab4d4c875afcea17b54e94f4b5423b40a86ae35dbb985ea57277bd196942f52bca89a8635015263170dddc6e06a2a42f52ad0)
    (by decide +kernel)

theorem part_0_0_465 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 18432, 20480, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x405cf23c088819cf559a73356a1865)
    (by decide +kernel)

theorem part_0_0_466 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 20480, 8192, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x307a775f8942a1ab1306d476a6a88c2e879e0a4350c2ad5bf4ded32b833be52b85ea1bb23f1e8d38a17a95648a82685e638348a3d4156260660d500aa1a)
    (by decide +kernel)

theorem part_0_0_467 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 20480, 24576, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1cd9bb80ca85c7b3caa874c16ad23962625c2e293a0d716a432b)
    (by decide +kernel)

theorem part_0_0_468 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x258145d926230bbbb914ef2652f5281491bb017ce3dabedb12ee6cff396ce3829219606b6c315d85106032a030bada)
    (by decide +kernel)

theorem part_0_0_469 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_0_0_470 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26330f47a16415a95e6ba04718466142f52b22562322dcd51585d8283e06fd83171551585d505a8c4eaef68baae2c0ba9c19781d8815a96fa6d336f4ec931585d9de6e764b8a42ea707b02a617a958126b16ae4db9942a49dd9dbec9510aa5c1026330f5eb4b1323c5a9770caa1b648a4eaa83e10b3863a280a67774c4e1761371a51a8e2b49dd423)
    (by decide +kernel)

end CompactNopert231

end
