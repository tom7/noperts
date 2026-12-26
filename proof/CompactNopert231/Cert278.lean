module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 278 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_86 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3ecc39376b6ee0b15a8cec93699955c9177807a5d802c92397545eb0cb3d759d1cf7aa06e4514d585d846d26f31f4c3152b39bf65407d044c541785aec621a6cdacea062e33c1174613180b2f4a19a3240715162d305d9fbfa410ed021a2d0baa1098b0595af22458b95813514345bf32b6255845b06ea099b4ca0392f098316add9e6ad5699f47a6fb6fb8f74e5d828a2d59836808602ca7d7ee928178eb5145a7758c4f126f4e70556c8e275430262c165f162e8955913734bf9da868b558de555750d2bd6818a84efef39924f1062d51659541a649a85a062d33a1ebcccac38995d0bc6145aa766b39439c5a25c32f904c702ca9a21c1a9d4516ab46ad3f6ca0ad7ced85169dd92d70d20c52aba6d8167de25e6d5b1389d92955df56e872878627145a7743f2a26bcdab627564c17196c53698f14ae36be64131c0b2c3ba6ab1657f527c8c57f09d7545a714e249bcc8)
    (by decide +kernel)

theorem part_2_3_87 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6d93c43905152b3b4655c2e2c38a8a062b53b3cc66f637a4a045a194d1509e016c5ba3b8b045456acb8f45c4d9bb393dbcb7ddcba9b9b2903afe8a28b56a35acf32b6e69a5a6501ec1b08598966c56930ad902a25c43e809020038a8391f1f3bf88f0d7320e74a14527306e0c95b91813160b26f1ce2ad7e16f4145497c4ef9bda179993749f51456975e6a524c4eb85b6502638164433054be249f19bba2623106574e5562a2c86e427191b7619486a734bdd53e978e66ef94c5ab3883ab5517ca0ea9e29553751785bd0f14ab2cd93e8872ede2fc5a74c6b60a48175931634d2630186576777749c51c92b4869c84)
    (by decide +kernel)

theorem part_2_3_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_3_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x78a62bace985ee2b5007c130a0b2c68e5819d30bdc56a2cf9e006bcb4f985cd33a130a0b22ae5a1369829485ce4ea48ae3180e51379ae603473998317ad46b04f6b53c13d1b9e55202ed5067f30b8ca4b5d0c8f4191e29d266a17b8ae4ad1984c482cb2b73d3040b56a01b69534fec46d55bc4ccf3566345a20c9007c426241653775d92b42c9ca44df6e35a299a2d520ae8c3668b4e2540e14165b6b016fb83c772b62733afb1bd21e58cf1689dc2f7e951953c5a94c9f28e9abe883ad143c9a176b6178cb43c5aa8caf26e620999854f16a5c9d9aca64b7dad4c0683dbabbe298f16a852e7f1aeadda6e00e78c519ac5a71c1e2d5a654c4)
    (by decide +kernel)

end CompactNopert231

end
