module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 212 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_230 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x70984c3c7c0e905ed5595bc2d1ce97afa4f720b586f6a432c657916d5761a05a91bb25275ed61700e34a1570b9885195ef4d0b759fae8f4228a154994d48c41953a3f032e16f9cd2f67a04174587062a3142f1ab18b7e2e9d4f71295b33e6584d48c32a3b7fa56e1d80e1d77571bd0269a68ce378bd2c9b5d13ad72370ac29a20b4e4273a94fe9428ce723de59bd3f78f45c000a0147ad748f971cddb95fa17b58a15a9d40871eff855684e6c4f198f50c513ba9d176f759606d4a4fa6cc7ccc78c419538977f395b799710513483760745ece47104aa6b352efd4eda9608cd1882eb7328c9a673b34ad3904ea8e2dfc43770d23968622bd2f05fcb194a54d79c41944fbb8d1ff5c817b44eb8826130f3914d1ecd4d2bea978c4ea17b73830bd29365f41ed66c8997dc9980c27b52e9bc8e6489f26b89e554397e3c98da45522a17cc4f6ab12003658acccf16f9e1c4d185dc9c809e512af9b346d4ca36a555aab808f39bf73388096e0c1714da91cadda216526a41f802439188591b52275d8cc20cdaa92d5b096627b5589b56ba4185ed5634b5ae8e617b55899)
    (by decide +kernel)

theorem part_2_0_231 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7a39482f6ab72c9934e1554f9323b42ac4d50f167b0617b56ea7105c6a815a958ea5f59a1a05a754a8b472905ed57b8f1a0da70aaa290c5b21ca702b9a70bb117c3be2dc185ed5bae3b7ec3a36b302ada103b14ce920b8eabb6a9a03f1c1deabb18b202f69dd6a3816b0ef388c6b8b42ece83236e76ee060b654441772fa3cf2e0d48b8b40ea7a69110f0eafa7184f0ea8b56ec83599ce4735c5a175ec9179040356ad9b071a1f3bd171681d8f4a29e0d710abeb2eae6b8b55704)
    (by decide +kernel)

theorem part_2_0_232 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
