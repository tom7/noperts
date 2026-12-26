module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 284 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_111 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xee3a1b221af98048238f38be02890a89c6199b77cc5f8df68769eee853c54179acce23667618851724b0184c49dded739d25705a4656c816309ec53cfca716131787a3b3eee33719a9230bae1704104d34aea85491bce6c6b64f09430aaa19868da350c2b3c9b761becd420aa4bb3082a3605666a0e76cd65fe2d54f488333009d0cbd39c185ea5540b50e1ced13baa17a84f3adf3a4e0f30edb63ca17a84e99b72f5c6528205ea13aeaae3cd37552f3382caf6a84194a2ebc8851ddea48064afebf77f91d10f6284194be168f43b61732a17b44ebc0324fa827b158f30b68417b84ea25b4f3e6ba9525ebbfb6d943105f6745e60399c7e6cb06940a489f60938143b0f46a559297ce8e30e6c27b12fbf99cdb614fe4477adbac369a86175e67b00dc5da817a84eda3d6ea6ea85ea5550e411279321b27bd7abd1ca29bd490dbaaf254cfc619bd2ea8f251eb8378f413d4176710bcd99717b3f7a6faea86b68b86b77cd820ca8b9366fb27a4417645d9f608eb29e585d5e9eb1159f1db02e195c337b9a916a63688)
    (by decide +kernel)

theorem part_2_3_112 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_113 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_114 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x147491da04bfefa99f761984da7105d5d4d1c865cb18142e689d1394ec6d995273b48ab3e4ad666d391568bd444d3a9e5739c02d989ed555b5c75aac060b44ab38c2dd3b84337ca2ae765c03cb8253b5c720836b21a9274f50dcca289a723b9dec9712d6516f02dd97ecd390629434026170f10134afd361736e2e3ab44157e2184de91a9d16da055b349432c454f7d8d73099566090e26946d7b519abdd44369556826270f3a4024989ed53928cf251c1d88dde4352152d834863bbbd339e02f6a4a2b4064c4d31e5b37d69eeb91a512a5055574d5964504d28dcf63e684)
    (by decide +kernel)

theorem part_2_3_115 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x985c3ce7db3aab2c64524616b8acecae0b6fe528205e91b5d37ca2aefc9905e91bb5720bcd53885e6e3438cb3e9866f6ba9c14e9512a82b9ca31ac1b39fe1df00485ed48e364bfbb245a61cf54336aa8e6b40c3f1b359cad9a42d7d71a341313879ca556eb96dc70aedddc64d69d3178c327952f6673fa1a86153f2f9d54c5b7ecb1906f485d5a8cba0699854e56d0239700c690ab8577905e955536d01c09890a9ed650e7d9b1018337b522b5c272e89cde1538afb1a2169e34c337b5d4c36fff082f689ce86d5ccf00d4e792eb0514e19b52ea679609e9ee4c53495d8d0)
    (by decide +kernel)

end CompactNopert231

end
