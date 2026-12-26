module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 152 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 0, 16384, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98cc3dca8eae715955e7b609392caab4db362f3f6d6be62cba2517baa6664a8e534aad2f6cc2daf4a5232315d4fb74733452ab6dda47dead722e5133ae1cd66aaab24195643d5fb1b4f30eaca2b43a937d55aa4d864496aabf750948bdab1447fdd1e2be74d5a96da84ca2b41ed4d472e5c3872e1b67e94d48c8cbf71f2bcbaea6e64ab4ad920cff19f36c87a827b334e4d7662eed29a9139957297d67e5cef8d51289dd2bd877b37a92162d3bb1a72e1c45ea1ee391311aee2d97a37bcd321aac0d76ebee6b48c2eb4e5c2b8ee7bcd58cb7be8eaa62d30e55730c8f14aa4ecc5c676a556327507db954438d55c17695b28a4e5b543f3bed61b70e654f15a5d4ba86702253c92abd6ec5d9acc11a9389dab5d5a4bfe82356713ad9969876c5d8869344eb88e1c72d3872e5c469cb8)
    (by decide +kernel)

theorem part_2_0_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1dd71f5e8b5b26b1ad601d31715d2d1733d66fbb6f50ca8bcaeb383cd9efc773f8d2c2cfdc578d382cdee4cb1e2181bb84e33795d6e0eab76a9cd255638c956679a25b5918c235724a20cae91bff4754f8c5a176680d27a8a195a70eed02dd6cb6a1525567f4c84f4aa8b8ceb5189e9551e6f4986770c9985565c4770bd6f64aad8a164f33ae10f51f384d5f12aa87b8343337aed2a22f53b0fb09a9a72591e55c4c5754ca6989715115ab02f5c8dbbd9a8592d0e9378c54e15eed539f1c53b2e517a2589c39d5fd9456555cd19c259d6cf0ee9ca5e51f1e4f4a0b2ea7e5c6aaac96855c44b8777609f4b38bd2a9bb5cbfa8b8a553786d6354e2ac6e8fdc75694c4045ea7546f5250c2ac6daaa75b594c578929e3e267c9b1c999454944f214bdb2c6349b1a704971184c602c8b8)
    (by decide +kernel)

theorem part_2_0_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1ddc77f1107ab4816ad2ed8d985e6c8c2ad94ecd2bea17b84eb682db9f5ff36a55d7ad3860b9ab14ae23874eec2f738617b4eea2e1c99fd14c2d5aab5634a6205ab5532df79a582b9f32c72bbe3b1a79e0d64cd80c5ab39ad4fbec96d0aad81ed9cc2f5aae2d795eebc588099b9a9dbd98acc175c3035b3985eb558631d2e28589959305da99c7a491ec2e6562b51cb2a70e21738b675e933b541759067f8e6542e5ad29c669c477768761ab9bbed755ae209d7220b7d3c87a11cd1bacccc6e1840b4ea9bf19da6b7107c175653b9aa9ad9d5ccc29589378244e08d59dd88ef6a1da6b8745d0ed36a8a89ebb17d98571ca47630c8ae35a4625e9c5d885734cfc6368d125c3871fcd30bb66d37ab1d9ab281d73730c8b17aa63ac6f9396fb3aafc3baf55098f2aac85e76a3271bc618e3ed0bbf1308b9ab3143e9d7ad09b9a1a543062c5ab7e66ab329c3871184c602c8b8)
    (by decide +kernel)

end CompactNopert231

end
