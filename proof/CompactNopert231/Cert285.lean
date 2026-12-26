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
    0x7518175a17721e2d0b5cd759b50869decaa8d603b5af1b3ac3718c0a74a03062d5a9271fac4cb8d54d301211f00e149c6d7649d9c6f905695548529e90eebdf8dd0a777e45650080bdaa3c5dcdbcecfbe2e4ab583aa9a70baa192ab16e075241de02cec601c2f69c52b69d2626587498878b02e3d5f3d3f93d2544417382f884c4e1e873bcb06169d4f9233e766d8a8b548c2ab2334521faf414a35242e7d19d174e35755640876242eb51438b63e6fd435405856d33854938e4fa7ad1bdd21c48fb4452c57ccd400c2832d5b54eefdf7c5baf54862c5a923d532738f42df9fce9e6cacc01104791d485aa38a58a6ba5f5355242a3bf19c4598021dada9c62d60138993c202f49c52ba4b60830bd4aa8af6e4bab58205ea13b49b83906aea4e595c0a17b5429518d0105b506dcc9ab5e20bb291b3707cea106b9b4a17b5429542ec6e28b9b234dd9d62c01217b44e96d0)
    (by decide +kernel)

theorem part_2_3_117 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_3_118 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x26130f297265169d1edbe741a82e3f8fc475c5aabd6f4d1e29256b419d3e5c3ad35c26271865897691439d327942b48dd51671ebd700ced485d29ec7ac4630b16775329da48a5b43c5a935e5670eef0ab4adb8a6c59c6ea961da7b88176d3a60a4e36ff28ce6e5f26a0d2155479432154f3d76c1ac76a42ebd307dba827b556e4c407d4b4361302cb380c17b54795324b841c26130f31e7831b8bb913158da60739cd3325a4293f5cd570f48bc5dcca9913178c32d44bbecf31ade90bad6b2fd896cb15132785a75be8d0c0f1ddd2d40bd277627a39f5b4e8817a46ea0eca4a690ab1a2ee130d8799d8c6b0ed96dd321a6f0ebd706f2a691853653e70acb9c2b1ecb92edacd4ac98bc619738df20bd2ab5cb0ba06978537bbe808fdbb1a0d21569ed320bd4ac15ca417a5569a25c09c90b6fa2cc3652b4e20bb93d99346155ce1670c4f6aa804c1e1e6c6813a7b513daae0483f4bd34d4cf682ddfc5c87371d5836c32a2b4f276046f9419b52518b589d25ecab844a8d28c2cfb5f30985c3ce0a4056ddf37a185d3f64c27b52194056276192f62050b52375a11a)
    (by decide +kernel)

end CompactNopert231

end
