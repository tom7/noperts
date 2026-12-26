module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 225 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3f17d23fe4da7289df9e709a72aae1adc5b45e18f896696c969623be1af38832c158fcc39b4a8c0364132c445a42b636a9f803d23300a549dcd057b483153233660683059c33ab273904d22331c60683059c47eca1dd1bcf7fec9aaed79caedec998af075cc0ad3904ea4e7a4169d573ee85a62a722640915a6adc74219b5410af691d80d0e0b387d9053b87dcc970188f689b8b3389acc4d2e4afa034382ce272e5cb80ae6cf7cf6677b02e974085ab55b38124262953b4b38b1886be2d0c88042da30bae331085ed484ef93975f6f2da5bd8815af105d9c6d098712acd6eeabd0616a8eeb896f993da24e15b272e44c1a46b8f78808374a4769ca166234e2e6ac84d3ab0260c1648c3b6e6169d1803e868388da630c5a76619b4624da67080d395d32db08ad3a50cd904c282c9186f64c2d5a52e7c130a0b2798f6f26d385291be57e10b4e9465ce0628fbb0c88b14fee78687656b45f4770c5ab51e994fad3e81bf43f18f3ce100ea8882eb994762b0ce8678b52cc19f3c76395c11a70ab0ad580c8def953a94f62df24ea8b44195db9214cf152ae04c282c84613080b2)
    (by decide +kernel)

theorem part_2_2_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_2_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 8192, 16384, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6ae6cb458cf28142f69da93e312a8fcf1044ce2b169c2d4451984c282c925effd0c5e134f11b159c31491182614164d37e4c578156d125047cd64d11e2d4a39b38d44e1156a747060a9752d4f3001658b4ee92509ce08169d58d336356b46b2f5b640a58bda79213ce48e796c616ad48a6ccd86e5990618b56e49b68c2624164ed4cccbec618b56eb5934478b54806ce00caa230ceb4bbe1fcb53afa7e0345ab51c3548d5662d719d6c2aa65a6c16a44d8491a2ce5b1245444a99128552597f52b11004431649e291351a1b731e4d9ca5d4275a781750b56a3c92ea70356e3985a7520af9c42f71aa353ea4348ec43e4038a2d5065098905943987b39c4da01309fc9222f780426271064845de704)
    (by decide +kernel)

end CompactNopert231

end
