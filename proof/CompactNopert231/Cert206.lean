module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 206 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_208 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbbe84c50d702c82974636e3423c397384c0eb5bf61b73278b58a18b53267084d3aadcc6d9247a9a1d7646155118832bbcd481fc7e268aac063e2402c7c203aa2d588369d1d3f4417c1235670ba79dc9c6b60305ab5534ecd32b4757f74544617dcb8ce52ee37b4f73d2aa220bfe5e7155f71b2dbbed6942c509f64738cf734adff54896a84fb4df33366c84d3ab1ba9d09d46e35da40bd6dcacf6a59516ac41b591fa1a71c1fa463de64239e5d34279d4d58c41b444961824dbddd13071bd5be7172b2330e7813d8b506d50f9d3d66f75655abb52367b1420caccf7cad445b42ac688)
    (by decide +kernel)

theorem part_2_0_209 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_210 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_211 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x136d246476942e878a8ebd492cc9338fdf740a78bdc62d5dce74d69aa879536aca075869b0179705e052c5ab75989294e4ad3c49b262c5cb7575f9ec9d40dfb6033e2d2ba62ce5b2464d3942eae9ed4e3c99325be63c5c573c88d0a622f635e603b11a01c0d59dd4411a5c2ad8670f46c5672cac313115ed55c41aece14edcaa91798ae9eac736b85bd0b1799d638bb5d92a6f8acae8f8e616795c10b17a5d64df4d420f6bae75a733f68cd692cae24a9b597b6c7c997380c85980b5af7b7745e7316ce35de2cceb1ccd1c697042c5ee349c0273199a3dec4a8879c4ca787d68e4d40930a5ca770243c813e6bc68bd67316d4ecfe837c4aa9037556128b59814b17a5d60cba96e0b9982eadc58bd262ca1a77336a61c45da5b814b38bcd2b884)
    (by decide +kernel)

theorem part_2_0_212 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x16886331a0cb1719d0365f749dc08315d1315d269554773d4d614b1719d681ef1a0c2f2aaa9e993e2555a67ae21d07a124f285d65a2c665b542164f0bac9862e37aba4859392edf60a66156be4249b30eba6db2ea0e14895705cf8be5296b0290b92a929de2340d2f0aaf72fd7e92f305ca5553c3d81a8a155db2a24c2a2aa4929da215deedea9433495d71b9608a7f5e4619dc82965e50c5ea49adcd3c89e50aa5a51748278cd16aab9634b83a6b48b4c17435533ce6528e7e8209c994c23ce1b1598b2b18259c9983345c2756eb7d10ad1e91718aeb88072d2a2bfee9352bdc174e4e622c5eab2c4ed8d10b172a99053f8d065938cea93b71235dacc184ca3932cae928c50dad2d67509f58c76583990b995179432aae3c458bd52d1ad8964e54f6a759211e5bee6625759492c9c975c38519740a92a8de18b728592952d12504e20859c9570a3124d93d3124d947c54493526bc2654da95c01b52c515276f2684ce420cae865b8605dc51dc90aaf8ce50fa05c954c07bea149ada23673d294aa0aaaa8f9164a541290234dd654b471d6c1867b24a79b7d800caaa01dca2ce4a486d6a1f2626d6c3ce9ea59c42e97c49efa41862a4ba41e106b0886fea8300ea8bd2e91933c8b27aa538a0)
    (by decide +kernel)

end CompactNopert231

end
