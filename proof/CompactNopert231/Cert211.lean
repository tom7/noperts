module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 211 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_227 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x647eb26f68553c756a4e930bdab760e2bac185e954ed9eb0c2f52ad93cefa4a5040ad42764294bf5560c2f82e59d57b4a20ca6b3108be12d413da1762bb1015a8ecb2bc0ab520305ed58a54a35b8de084e295af105d11339daa8e3537b441755ea726dd5060cdaa973d815473b9a05ed3ba8a7b024ea9c78efa7cd7ec57b4e2957be580185accb20309ed0ba47cdb34b43835f3897f82866a5fcf2dbaa4f0e1ab3b63e896f02c416f73c001a47b9a7107551a39b9482f4aa3a192dddecf40bda27504c4e1e2a730bcd28b5086dd75dd02b16d2f70c4b7813daa0caa48caed7ac433eb9bca17b54295448a33fd64cc446bc4175bd3320b4eaaeb04eb3481467bb669c8275a427fde42ab623da20ba5381d613a4c2d5a5dd71148597b19b4eb415c5923beba0a8e06bf95ccd65a105ab553e5694876a5f14543151ddd4f2b1d10f16aaa344ec2b4cc13ec93630045bef16ab6caded5065a0b6e78006d93a072046a7fda0e7b886c747a9ea557c6db44ef800b5c5aa3883ac0989c3d34d056a14aa105573b76b26292e9b2d8576405aa13a1a986ddb9f9ad422eca354cd1c4d5a832a4c0b5b34e7104534e173964e8fa547674cfe7c7059ab389d4c4)
    (by decide +kernel)

theorem part_2_0_228 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_229 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x70984c3ce3414c46ec74534e16996f933ceb55e8d3855574b7585a2e0149a58c939038615a526a3e731d006f5ca16ad54cb804361e6e3e02eb52982d5a6e427259c73830ad2ab5fcdc436ac2ac355e416ad5688)
    (by decide +kernel)

theorem part_2_0_230 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 24576, 32768, 16384, 24576, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7770987c3c53cd646170d569cd6cadef59a15ed105d829feea7209c44fb48cf849c5862ee47b502777a7f12f478829f65d12a3be3ac5dc897b44ea8d8edcd63edc90063c3678b14090e04d62831fd4af2d5dada439ab9194613541751c539c189ec4ff5b38893edd4eff9c8d7104eb93ac8d0098ef46da8bb9a413a236196a7477d1656906275ab1d8d31ea6580a27b42ea680ce1c8d38955136bb654dacb512f189be93e34f733a104f2aaf47d943a09a355501a4d5b1ed4368c2ac0a4ee0f04f294a36a44eb4b7fda86d78558cb8c42f6ab137049)
    (by decide +kernel)

end CompactNopert231

end
