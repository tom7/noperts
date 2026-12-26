module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 75 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_326 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22528, 22544, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc9c5fac76741a099007799708b5b13c8176c03ccc68f523c43b7c315214d09e40bab06ecb5ac0bd2d9f3d4b2073154b2c7904177a48556ecc7f3352e6c36c66ad09e40ba74c3423a535ce515c9a5a4a923c4176306d57540ee3723f2d3ef1ceea7904175a8aa980753b39a71a217c38ccb417906eed43ecda1b1dad9a6bda69af8a1bc8177a58556eec8332d2e46ae5143505e413a14fbb9a16da45367626890f2082ecde4757ad2c725386eebb97248f105d685ca781a75e648f88ca3da58eaa0bc82758fd994a5ba34dca0a186c25b226af8f2082ea9f77342db48a6cec4d121e4105d9f5003c985aaaa1d9b87e80bc8275ab9bbf4ef39244948d31dc05e413ad4fb756d39cf2c931a3776f48428d65c58d4e15f539b2929ef20c41975a4b7b352f13b7055a55027902eb40e00457165b4d3b8aaeae73c72a13c8176737146f4997e3ca328c1c424ba0bc8275a)
    (by decide +kernel)

theorem part_0_0_327 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22544, 22560, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x31530cc32e9a7b4797832b22ad09e40bb686f299a0f432070feabcd6a4b1617904ef15918b14b4d534adc84e54a4848ff08f185d3f0d2864f20955665d66dc4ba1db79061742997b8e6daacf8b314c6decdd4ebd6cba8e7906174b30b1b545b4c1b9dd536dc0b11cc1b1e4105d5b7c86c51b46ea8619a62ca254f2082ee1e99f3a62da3bab0c39a516489591e20bbe42000da4846e2c996d5375139b647882e804d3b7d582444539d8658b73ee9d2de4185d078b129910965c5a496fd58e57d11e20bb3d639a1f68efe9f4c85ad0d90bc8375a877f5bd8f0d9e40abc0028ce04cc58d745a97ee76a9b617904eb31c6b4592fb9d54cdbec5cc2a7904174aa47dab74d282b5a4dd2c32d3154771e4105d1eac514a340edd0f9365b4d34288f105d8af919f6b0dcac1cbe73944243509e40bacc3bfadec786cf205540fe7fd966453564b3359dd861a1063c830bbb51691fa7ae526ae254728491e20bb16e2152caa3bc0d236967ccd247882eb3faf46164e47fd551d96f66cb134a1e35e4185d13f108a2c544dd5bb19a43c830bb08527de498d2e76972b566fc46a1bb790417630ad4152d00b8549ad4aedceaa7904175a)
    (by decide +kernel)

theorem part_0_0_328 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16384, 16388, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc845c82f1ab3788e561a1f5afdf813bf820af02bc6bc4176d13cacd0f4640c4055ed6896505e413aa87c3768b2c3064c1eab544bc820ba84)
    (by decide +kernel)

theorem part_0_0_329 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x716b0d13490c46895519fe2fa0ba62e25d7febdab34f2082eb00d77560de35f34ad3af2cefa79041748)
    (by decide +kernel)

end CompactNopert231

end
