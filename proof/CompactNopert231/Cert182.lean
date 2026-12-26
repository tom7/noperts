module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 182 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_117 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x28f85330aab71f955a2a614baf8c130b8795854fb7a4e33481ae16ca37365f5fe734b461751cd4bcc3352a7815abb3138404d4975971a14c2a1aaa34eb9fbc822661559d1970c33529c07c1313879e3334b3d17a94e06cd501933944327005651b2d2fa7fc1a5a313abef96e6918552e0195884fad8762be63829c87476e90003b1473c98001d3524a1959bb421a82a9b01145106fb40aa9840e98d0687a17d3cd7d67bc66b2886074ce230c5d0fbcf3f512461568d080f95ab5d995de9cd195158c12b4f0fe1246153e5b3a509b58d7c03eb9b3c847c03a67158652f1fe1246155cb19b6c81565d669378de054ca2b186d5d2ee8350c0aa684)
    (by decide +kernel)

theorem part_2_0_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xb089284d2617ad2ea37a6dcb59cb2333089a068cf0182f62d42b51b8ad618569567398079905b18a4f24b0193158c12c77a37130b16ac90463ab02862a55a87f5e998c5688bb157aba4d276a6b485af3d3ba5e5a0114b7d35bba972d6201d7248411722d9a3c7321ab23cbd160753dd309ab49e57df8556cc5d1c542d5a5d29aaac03ab6b4102f509dc7083555455082a7829c8c298af5bd25028969038c4a71a793accd6cc05094eed384813138799aea1d68529bb50bd4974866c039e554877bf1dd0182f52452859b315474512d2a7eb18c747cb18325a054ac2073e98d2264e3216cbaa1e792f72780c27b1419531530d8413d8aa726446c504d52aeb7316cc585f02858a13a6024d1fbab74b20117fde2895b89ed48652a665c76a30bda9753a632d4b62eb1bc06292eb05ab52658d0)
    (by decide +kernel)

theorem part_2_0_119 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1af839b4c320936a42ebd39e332d9866f4bb1d57010fe2a0829b42ea2d0c92ae285ed56316332abba20b4bb402a1bebb32b59d1a4a838a6f6b125d5078b695b1956d513d897634af30cb6c5f740cda57599729c634f4819bdaec5077f42d2690aabec14aa9c619bd2ec6cd336a86310c3208d9944195cd0724d1356ebe8d26d018536a4b2b763893443cdc9c2706ba40ad9bd2515a99e90c0e3080e2350bb720305ed48a55b8facc34b8235e20ba96931c7395713670ac279d3e4c028adb8043dac4883692f90a85b3ef44a27b12ea710)
    (by decide +kernel)

theorem part_2_0_120 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_121 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
