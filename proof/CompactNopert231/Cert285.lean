module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 285 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_116 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1d4605d685dc878b42d735d66d421a77b2aa3580ed6bc6ceb0dc63029d280c18b56a49c7eb132e35534c04847c0385271b5d927671be415a555214a7a43baf7e37429ddf915940202f6a8f17736f3b3ef8b92ad60eaa69c2ea864aac5b81d4907780b3b18070bda714ada74989961d2621e2c0b8f57cf4fe4f4951105ce0be2131387a1cef2c185a753e48cf9d9b62a2d5230aac8cd1487ebd0528d490b9f46745d38d5d559021d890bad450e2d8f9bf50d501615b4ce1524e393e9eb46f7487123ed114b15f3350030a0cb56d53bbf7df16ebd5218b16a48f54c9ce3d0b7e7f3a79b2b3004411e475216a8e29629ae97d4d5490a8efc670a81c86451aded660bed7142f624e2b5d25b04185ea55457b725d5ac102f509da4dc1c83575272cae050bdaa14a8c6820c95d32c209ed63b291b3707cea106b9b4a17b5429542ec6e28b9b234dd9d62c01217b44e96d0)
    (by decide +kernel)

theorem part_2_3_117 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_3_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1a130f297265169d1edbe741a82e3f8fc475c5aabd6f4d1e29256b419d3e5c3ad35c26271865897691439d327942b48dd50abdac8cec0a4ed714f63d6231858b3ba994ed2452da1e2d49af2b3877855a56dc5362ce3741c43496cd744fd2b1852755ad3b7496834855515f9320b4eabe55442bd4c102c49dd9188546b9c39c185ea55a64b841c26130f31e7831b8bb913158da60739cd3325a4293f5cd570f48bc5dcca9913178c32d44bbecf31ade90bad6b2fd896cb15132785a75be8d0c0f1ddd2d40bd277627a39f5b4e8817a46ea0eca4a690ab1a2ee130d8799d8c6b0ed96dd321a6f0ebd706f2a691853653e70acb9c2b1ecb92edacd4ac98bc619738df20bd2ab5cb0ba06978537bbe808fdbb1a0d21569ed320bd4ac15ca417a5569a25c09c90b6fa2cc3652b4e20bb93d99346155ce1670c4f6aa804c1e1e6c6813a7b513daae0483f4bd34d4cf682ddfc5c87371d5836c32a2b4f276046f9419b52518b589d25ecab844a8d28c2cfb5f30985c3ce0a4056ddf37a185d3f64c27b52194056276192f62050b52375a11a)
    (by decide +kernel)

end CompactNopert231

end
