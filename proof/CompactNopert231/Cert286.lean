module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 286 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98bc3c131787b5deed508ab2818bd6ece89713604c661edaa0c46d1cc245460bcecdb3229e15c0cb1785dcb075837050c4cac6b2c197957eb6a075ff54315a8d2e2f0b007b355e34a6c40182d4e2c062b51a530abdd3f2010b172aff94bdcd710abac4216ad5c06b697b6a797677ab65755070b56614a5456cce1162e57c4db8de8ed14668b4eefa368dc263b0f78d86416ad770be098ec3d361c8ec88618a8cedd6d2e399396011c77bf1b8686f3e5f91880c5aa316f7773b679c22c5aab75b530b7a0a2a5d81b52b741be37be3a26bc18bcaf344ae83c5ab30836b8b267a3a9cad76a9dbd77898516acd2ca7596876470f754516addde30c8515ab2513b8fbafadb44aa8ac2fb73669034761ef4760730b54bbfb64c8e25c785502d3abf77d95c1c87ba3540b567776a8121040b4eab4ee4d34a73d9240bdab7d98f9a47656f40ad2ab02eabd3f989ed4bb62314f0b4600401183c70c3814b3892162922953444)
    (by decide +kernel)

theorem part_2_3_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xcae1cd35cba205ee33be87d56d301dfc4c0e25b011affa2e17b56697d8ce098cc3ddf2ec2d54c995a85ab33a8c098bc3ce070f0e8d754e7071a9914c6ed59841977d1c6877d98a850b5627628f973ab0626a9767beed7f4731354bf1df0098ec3cbf9cb3b1873752d0f4790f46eb8b52295423d21620c2a12bf37d6b303653b5b50285ab53bc4959b98a54686ec914b105d7945b38418ad4e9b31ad0c3c88205ab53ae538c92f2f08d61727b0a300e18b56994b47109b06a1856ed6303aafe1a8615bdc8c1edc1d47f4d51185d7525f3b8ef62062a1ba1d9b5712e57628b8a42e9684)
    (by decide +kernel)

theorem part_2_3_121 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_122 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_123 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130f879d26f27c42976367555a5c10b17a5e97369e4d764692a34e60b5f4d826170f60b3d6ccc3e9caebf5a85ed59a54e3caff3a849862d339e27c1313879ce517a7669f1c18a3199de04deba65df1698a1b536b0709a70aa131387bb657100cd1251cf319ab0ba9c16e7076616ad2eebefe1a896d0aaab6f425b4297636f9973930b56aa6f6432b82056a5390ceaea79b29cf1181eb3650b56a14abde5c9cc2d5a9de7dccee50616ad5c719305e023e6d56d485d29884f45c86f2852e9a3638414c94a7154d4e8aaa2f2862ff73984c2e1e9c5249ed377a3a250baaee35a45a4c31719ae4be7026270f6b931d2502edfac475a862f3165db2d5832c5eab4131387b7197a8d710ab69b23facaca803b964e768bc76b018b96694a945b0d0aa49c553d4fb58765704345aa7d1f4634c8ba8b43b42974f9d88ce74616ad5ce39c82d5aad199e44d3854eebec575d835b42aeac22d985ab55a11a)
    (by decide +kernel)

end CompactNopert231

end
