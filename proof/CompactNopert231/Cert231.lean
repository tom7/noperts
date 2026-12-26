module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 231 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x984c3ce081249ea688ac3e2547e7eb560e2851e1e0983c3db55ec148ed271d311ae172d4ea8c26170f73f48a5e81795555838a15426170f154277d6e779b35b504e8f0a18b9ab35aa301309878e0ef26e28c317ada7ab904c261e2c0949bc97e22e2a0ba9e5bafb185ed557db6d8c4d524fed9c72130f879646fced90e4080198b6dfa981cd8016aa0f149345ed586bee6b33678bac3380f214f2eba032a2b30656b390c269c2abd2d8426a53f1338e5cb911bc0b269c293099cadcb94a341b62713aeb06942ac0f94b37ac6c560a702b62730a58c37cb192d73a147df1237309262a2593521b28a4e2b58d6378a293a4cc7d262bda8d605a8cd96b6ccd16ad479538bd6438a52773ef48dd855e38ad4375472ae7bb2678a5376a3398dbe4768c38b56774eb1d402adffa98438aa10a89ccea674f9571a36c52775849fda99e2a56211a)
    (by decide +kernel)

theorem part_2_2_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261f0f3922d2552e6bc4a18bd6d7c51826170f2f6d8d6643b1171685d4c26270f7519c51595527dee3163afc0292fd5e015672d85c5ea0cb104c4e1eda67082d5ab9e2ddacc0a16ad52a436fbe0a9a83a4a050c5ab54ae26026170f23936b2bf1ae2d0baf3cd905ab56372edae4816ad5629374c5e5cbbd44d50db6ae33c7e6d62135436b92e31a0989c3d1e3407151de857020c5c0c204f68bdab306db3e10b54a7a9a0cc97133b5b764702f5d8105e4f3d06b3456930654fa6d6269c2a99ebeb556cb17005ab664013a385003bcd3486dcb09464b62b49c62d3b9acce211dd59311e0db1385d7d15fe3c502b518e8598a63c5a90cac22270f332eb560c35cd25a2a293864eea335f6d5533c54a7e5cdf6007e1d700dccacae78b44e94002170f2d43182f038d5083302a62b38654f58ac218097bf3dde31257310d10989c6195b8dbc4988d2ee6cae7dae638a52fd6ca21e4ffa0c6610f148dcfd6338b68478a546b6c594c5311a9f1741aa3b45605c8c8c5e054c5670ca504a1c6989d56a2fe10e2956211a)
    (by decide +kernel)

theorem part_2_2_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
