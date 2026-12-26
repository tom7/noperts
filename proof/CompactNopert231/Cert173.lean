module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 173 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_80 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x22d7918df12aa1317879ed32dcd5202ad3d286b657049292575a7fab8486dac3caa944af3ddf392a6d85bb697249682baca8eccf7ca515c89ace250ba3bf0bae10e52ea96728ba33baaa61995587c99439a82ae9bbd7c3c011bcca155858205e69207115cfb02e4e59c956862de00cb392a851f83994e76ef985505e32d98316bfe9fc8fe69113b6a001a6c7753545ff12eea00e4e4f31436bd13e458bd52c2e451d142cd2ac1470f93d0b38ab52d501faf808f331550d3d23faaf3c8f415d2eace4928656eb7f45639a7f1671495d313b43cfbd0bac4d12fdc4fc1ae902ce4b524a0d5bea9d1b552965967070afe01e725a412be66d0a690aaa3659d266d153727b2750f4d4c8a09bd491875d3eea339a40a9863ce902695520d11da667d1d9bcd6010998c0e8b1e6499c9531a899c51cf28157102cf0468cc4e2833bfb2380d19acaefaa9c4dbea0caba272ba753a5018d38bc92930d8e4ace8a36a59c4ce87bba13cafe1339a663ac5818af1d8b09bb8cc34022728ad2526b171afe517162b4ab13)
    (by decide +kernel)

theorem part_2_0_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1e51ea19f0cb169dd71bd3d6478b50eb450ab9ed0d13aa7486cab49cd8ba9e2b43a9d32e6ad43c50ac4fdd344bf1af2acb18f38b1d4bd8238d5d645d4f16a5a6c6338e55e0f5ccb38aaf08d90cf8668b4eeb753988d13aa341771ab06b8a0cea384d135b8c805e05ec0299aecbae283bb1334362708589d36c3e6e5d7533c52aa8e1cb90c2b80aff3dd150c95dc44a13166dc5119474fbf0530d9638b5262d3dccdfcf6fd6deb2638b52ea19a2e851d18a34e61bb1d1edad5b61fe7a51e281be01860afa11b2edc738b5262eae3f85c9b341b0aab733e0619abec39a2c38b52eb85d66d52dc0d3d029da91bb04)
    (by decide +kernel)

theorem part_2_0_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x77c0ac1a62b5422130f27ebb9aa442ddaa69452ed630c5275626aebfd1325a344ca237557277a958f4ed49b26511bad04c261ec1222d660455f5651499d4eb392d22262355778ecd5b96d50f16a5d8dcff104468ad50987c3ca73042e5ad2d62c64933aa6186293ab1adb3f6d0db8b0aa99446eb330bacad7ad13288dd6aa95caf514e0140c37de51419bedd3869860732b17c6d10844c96abcece47925569b972e5c0)
    (by decide +kernel)

theorem part_2_0_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 0, 8192, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x33ba8515953eeb9b24599ad922ccd808c14547cba9c718074c9e5754db0c5e955bd2ba4f8a558a320b1f8a3a08a8acceb720ea6d805642e370376449690bb1bb1dd35cc068accab4130f879887bdd2ea60925a88ecc94fd2a563198d3c0be034a2b49255edfccb611aa2e512babd468942264b5538f4579164b55c26759564078e6434968337dd468d37a6341ae284fcef9af50a2508992d59b6192d2ab7d3589315aad472e5cb8)
    (by decide +kernel)

end CompactNopert231

end
