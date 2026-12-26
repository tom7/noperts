module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 150 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_1 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x786556b902a4ab29d3cbb5e929eb29949285d6d5ce105a9553976c6a04d523301c8846aafb4b2682c5ea0caddccb22c5eab70e42bb66e9cd0a0d61b166f4bad5fbe6385d526b369d080cf9c52595c0d7659630061d5489c54e85a72c9ea0cae1ca72e1a3f7ce0fbfc0b5645998585352432aa7cf1b9865b922460cd4975b913dcdbbdb6b226720bae1bb4964f95818d38bdc950f463a0c5e97539710b4f1643f21ac77c375ed426cb9a0b28bcd2b85ecfaa57b6d2fac865e9dcc6725240bbeb13559a85464f5a0b6b21416288787aeb17ad4ec2cf1c26faa222deac69456e8ef36e524cd2bb33af53434ab945062da67b15c262ec45ca2875c44e62d65b1c5655496781b9708f268e3c76f4f8ca2b7a9f9841fc9449e9286db4ced5392d0ab89cb972e15edb1cd338ab30ea58fe6f2eeac5693bad1ef66d2c770dd883df9aaa7c38e1528a473c002f332ee257e87d251525f9cbe6fb2f126235e01b44e5c3871184c602c9cb8)
    (by decide +kernel)

theorem part_2_0_2 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x354df68a7942f6ab1b8f554b6c657ab9e20bad1acedadd8dd658817356295a222bcb43b82aa8e1cb9b6a6aebcad8ff6aec6fc0673ce40ca9b970911c72618ad52b5bc4adb77215ab0bae5b65b33b8e4f354a172ccfcfdf394e5c5ebb573a33573ab15982eb9f40ed638acaab96e60fd76e5cd17cd15982ee54df3816abd22b315d7d0f99456555edb0ad1e91315591c5ac3d85ceac56655388e23abe6e29762c75eea83b9a413ae4b95fa712d46b88375959bcc8c8269d537d33b4d8e20f02eaea7735572a2dae5d78a9edb3dd3419cd3bb119ed43b4d736b97d4dc722b3ccddbefcc64cab8e523ad884571ad2310f462ec42b9a67e46fa34e5cb870e5c6f48b6be3bccd595573aad96c71395584aecf8f4cceee8f9594ad2f8e68b9ab95cbb959238fbaa5b8cbc38e233399d69c3871184c602c9cb8)
    (by decide +kernel)

theorem part_2_0_3 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2796d732c46a9dee7ca08590d54e3211c1cdbcad36af6e59b86eab4c944eee2ed8ce0eac26628e568df97d10702aadca896f334d64af495faeae58b46eb6e6996dcebf446f2ce698aeb928bf7b2e07ec9df6eb75c166e6ba987e521b4aab9e9ebf3b38b241950b76585d74b7cb5381734e287603c3ac9966d56270e1c367f3166fb5df7aa66b8e5753f5cbed6aab2e569ca175c372e235b36436a553f96296d634c9a37559c466c971b692e98a11bc96c92575b17eef329697aa617925eb3a6928e50fb2c8b36aaa396e1cb9e59dc73924aaa618c9c31b4aadac27dcfb3d240b34946eb724ef4d4659a5680b9470b7fd1346154076ac15994334aade9fa3d3768ef730bc8616eae8337a9d33d885e9b7762f1464de20cad6fcf2e0885ae19bd56a35e5ed5371c8ad68957d68d20956fbae502e73b8ea89ed4bad3972e5c3871184c602c9cb8)
    (by decide +kernel)

end CompactNopert231

end
