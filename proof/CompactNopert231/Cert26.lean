module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 26 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_107 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x26330f00541b7ac185ea4bb0990ce615a9531f814eca2b485d8c760e8e734c5617b88f94237259b5985493bb359e92a2154c704d49efab054f2a64f0bbdf7d0be4d04426f44c5e174b7e84419a55706dad80a5774153ed80c47074ce230caa081319879cec8fda9e20de1f611f249d1d3159c32d08a4d355cd974a2a49dd4f38a53104e469d1d931585d7d593f34c56aa8816e943655e6d62941dd223)
    (by decide +kernel)

theorem part_0_0_108 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 16384, 24576, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x130f8787baf14ce21754d8669a30a85d53028ffe7048dcbfb93b3c6aa9c40eb4f4e148990aa794ed4c6acf08bdbb5cea9c9230db1f7a9246155d687f4d530abc518ad52054354a8716666d8abafa0b5943081dd8a8dea6505bd898cefca61a92104a1c6f66c8334a6dd704c361e165c63304d4a92d32d5993814f4c6d3a6dce8914026b52637b6aca04c361e5b5f86be1292466903b1a2af148c2aa33be59aa60557eb4d8847cd4e85482a91b54f268a905511229c846856caeb1421bcab67bb1eb1e87c026a48c36b4d319d0f39244900f55ab73014e84ce2304a5b7f128605635040987c3cf8a4bef746988c2eb69bcb4e5f544678afa223bc23e0bf6cfd2a3060e548749d8aa26714d99b452ce0333bd95ea988c0ebd44a43373b54ca988c0e8823)
    (by decide +kernel)

theorem part_0_0_109 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c3e1e79f8923e599d6d4337b1d18559b09482f6b5bb9874e371514cb8031ec464337b122b533b3a417a558f44c82b52a5599af01e32588e6e9567582f6ad32a3736415a5529b0bea9bec40bb9536bc70caa19bda915a13ea905e955923e325e7985e913a012296062ae9523982f5a5d6840987c3ccfce1056955b0e0bece8c315a5d2d07acd5ca74402d2175b8f191bd0d71485d2a1f449ef839e8b8b54eb46d7082b4aaf4cad0faa698ac2e9730abf41797595572485d357f4237a30ad237628696634788d2062b4bb2e4d00730eeeaaa62b0ba1c2ccdcd9468915a42ea623)
    (by decide +kernel)

end CompactNopert231

end
