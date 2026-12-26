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
    0x984c3ce081249ea688ac3e2547e7eb338584e28550983c3db55ec148ed271d311ae172d4ea8c26170f73f48a5e81795555838a15426170f154277d6e779b35b504e8f0a18b9ab35aa30130987945fc2145e9315c826130f1604a4de4bf1171505d4f2dd7d8c2f6aabedb6c626a927f6ce390987c3cb237e76c8720400cc5b6fd4c0e6c00b55078a49a2f6ac35f73599b3c5d619c0790a7975d0195159832b59c86134e155e96c213529f899c72e5c896cc5cea205a755cadcb94a341b62713aeb06942ac0f94b37ac6c560a702b62730a58c37cb192d73a147df1237309262a2593521b28a4e2b58d6378a293a4cc7d262bda8d605a8cd96b6ccd16ad47954c30a461499aef48dd855e38ad4375472ae7bb2678a5376a3398dbe4768c38b56774eb1d402adffa98438aa10a89ccea674f9571a36c52775849fda99e2a56211a)
    (by decide +kernel)

theorem part_2_2_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130f879c91692a9735e250c5eb6be28c130b8797b6c6b321d88b8b42ea6131387bb8ce28acaa93ef718b1d7e01497eaf00ab396c2e2f50658826270f354b84d2855cf16ed66050b56a9521b7df054d41d2502862d5aa57130130b8791c9b595f8d71685d79e6c82d5ab1b976d7240b56ab149ba62f2e5dea26a86db5719e3f36b109aa1b5c9718d04c4e1e8f1a038a8ef42b81062e061027b45ed59836d9f085aa53d4d0664b899dadbb23817aec082f279e8359a2b49832a7d36b134e1542a457a5540e3be0546b0199eb4d97d366c56a38c5a7739ce211dd59311e0db1385d7d15fe3c502b518e8598a63c5a90cac22270f332eb560c35cd25a2a293864eea335f6d5533c54a7e5cdf6007e1d700dccacae78b44e94012170f2d43182f038d5083302a62b38654f48ebd57e95bfbd5db165930ced0981c6195b8dbc4988d2ee6cae7dae638a52fd6ca21e4ffa0c6610f148dcfd6338b68478a546b6c594c5311a9f1741aa3b45605c8c8c5e054c5670ca504a1c6989d56a2fe10e2956211a)
    (by decide +kernel)

theorem part_2_2_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
