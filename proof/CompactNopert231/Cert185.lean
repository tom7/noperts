module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 185 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_127 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xcb0b074ee6755116a5380cd8a4e29548922568305e053c5ab74c1b4da1262713a8686ec85d90c6208d8acc29437edd9486aa70b6a7962d598529713eb684988d55eacc835444ab4812a9db376c2a26a82e96cc2f577464944c4e175660460bc14f14aa9b23925a755c8b8b42ebc20c66ac18a2d5ba53e27e7c14d3054dc125b3ab62b39856a8d053c5421514c9eb062095d814526a4c5b545364ee63a68a152a2da68b780c29c9a92db0d2865da9876e0f5933909d31f5e225442aa6e9873f3f6d52a28b8ceab98fb8b49965173aa279b9c8b38a5d388ac4b3925d4c3c8fae0794036b679542a6f2bb1d6d620c94aa7238a344bce48a59c94ea0a44db85671044c84a9696705c3c966c406345a275e5b562ee0dd2289d89b5371cd510aa3e366a0e646f5722f5c80d16acc294ccf50da4516345aac79876d8458b82e8a03a458b95575876420fa2164e4ba3aad4d82164e561b4c93a5576924aaa4c1409967255a05da8cb252a0c7144c4)
    (by decide +kernel)

theorem part_2_0_128 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6f3e4a1463da2baed15d861c5a944a69a1cca357643c52875ca9b3233132f9bef83d420e37815b38a0e61eae7b150834f443c5a974c4c5d0616b8a888d56cd7d2473949fce8d7838e444aa8005a684c97e03d0e726a0b6b6b6641a24354c763308714aad401df2a4c0bebe07cf301a2839872b19327ba56ea4166d72a27130e539c190828ed5a9471699d31da6455b338de054ca2775a0f4eaacc98639b50d78b66d641fed736cd236be9b36d5da7647025487d2a54166cca314add8dcd341e2305343ead99ca295236796931b4aab34c7245ff4113368dd6f4fb91e8e6d91ccebed26459b55884)
    (by decide +kernel)

theorem part_2_0_129 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_130 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_131 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1dac7a6a4e857b4db25e30bacd36fbc497017160e4e38a90ea7b8a43b4fcad1cf3b9ac3563aa5140e51c8a9166148d58dc39db598142f52b124668573556050bd2b0a118264dc96967c36dc4dc100007265791e891978633baa6851e7c54923082d098b0597c841be4c28e9ca35242ec535abccd1430ab1a72746d9348c0ab1a89b32b7cadede60c523741debfb34e84123248dd23d8ccc51328aa1e8a425446ac6d04ff28b8a07a950abad814f9a591b95483c2a4903e0a2725ec53e8be45152181d1ef17ea4ed59df78c99280e88cc79a7a57152302e0fc6888)
    (by decide +kernel)

end CompactNopert231

end
