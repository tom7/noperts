module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 195 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_168 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x66e7b5c6831b4e476eb608d4595c0456948375ad9d63ce8569d55770ba26d28d579ed09a30aa571b760da30ab3fc2369554c402aa4feb5db90186d485d6767084d42aa85820d26ba42509a5a35517c82f363554daa0add104d40dd45d6391cc6d42a8b63186aed7733cc29a6d2ba9b6f1166d5604c282ca226cc2f8146d2a51cd9a87bc482d3aaf2da134e154b8124e208168d5817589bc2d4e579d6fcab43b77b5030cb3782f68555b0dac391e30aa63b9166410dd29d3f9f3a0309ed40654dae95541b4e54a01b26aac620e92d1a7209d2e9dad41570a34e413b4e2134b01e2c2614164d4)
    (by decide +kernel)

theorem part_2_0_169 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1ce9974e40356ab8f09ce1964516d081d01033b49c8ee5c8cc079c2d4f3564f4dddeb15cd71701d7472c699838b5616a44ce3d707ba07ec10116add69a129430c822da503a734e679782f62055c5a07586feb6105ab2ba6374a4027d78463dfb63b5672bab36e50f2e657b4eea8ff97136ac2ae1af6b1be215052f947d6d09a712ad8952c6d385499be458)
    (by decide +kernel)

theorem part_2_0_170 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3cd21866f67211ee3ba9673276f68e0b8f6ba64b619c0673da6292d458e1942215c755c5c04710679ff55e712eaa99b80c62995e7c4a705447b9a71db0ed42259bd9e859b8cebd58efe264ab78d04bae230b95541a0e6965892bdd18d06d998ae960f537d1c9996d5cd311d25896fb5c5238aac770ed6369cca989a9ac966ce7ba6fa6c03ba662b9331bce113a3b12d5b98b98d0715d89136c8dc4afab5155740df00e69c1c5958a1f6c77db865534e0e75243ac29c0b9a1f8bed2e644953942743ed8259a7073658ab4ab63c084992967073b168d970f69c7ad534e0d7514bf98db332b0b098905920d4ca5f3177205ed2badc8f5002e7541478de06e95fcbbc012e81ca1952ad99366a5ec40ad79c2ead691ef2b52dc0ad5982ea2de14a42a75d5a4f73ab80c7734a495702d58da722adc5839fb654c85834eea55c3acb6ab6a34e503aae5fcc6d3955519ab8dd60558e983b48a96e700b4658b9573667f6a432c5ab74bb6a13f064be13535cc9cb7258bdaebc1d56868569d52d4)
    (by decide +kernel)

theorem part_2_0_171 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 8192, 16384, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x11983213c29c817b48e832851e1663d0af685d236496eb4fc84239a77531d0f5b0ccaf69dd2be295c00776fd20b9eb3fd9959672d3150d9f1c00a23dcd386d8da497841c527cfe2b5989a8d28ec47b9ab2d50046346c8d7176acc0bd8072b9a66a67ab1b43bd995cd4a14d02614164d0dfb56ca8171d56fbc480d3aad47daf0aa6d3940ea6e9d0a9189ceaeab62b2b51f7cb67dad4fb8d47b4e5742614164d4)
    (by decide +kernel)

theorem part_2_0_172 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

end CompactNopert231

end
