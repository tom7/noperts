module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 287 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_124 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x984c3cea5793e2147d5b38492ceb16ae5553ab3962f6bac260f0f4e58b4e255ea807ef47ac28f8df3521a6f271c2adb31c031212596c05aacc24ebb5eb28656130b87b2e0672e4d93539a32da70b5cea7281f7566796806f6056bd6169da4e8e67082f6a4e87ce4e2c4b540b56adbab7d9ada155f632b1bafc07caa17356eb45de0a94982e352bc6032dac0b7d3cbd69a220c616f40b56a7564e4a4169d3e03ed4494b30b56aa6489da5a4c658bd5f2d848b38a3d5730983c3cf3919c682a7946608e8acc189d6f8abd69b057f8155980ce898acf8f56725ae075bc8601cb15a5d1dbda9aa1162f4bbae6130b879f0a7277245b829bcdf14130b87aa9422d6e0dd1315d4e07c5b10b4e9379f2bd764e38555c27892da149af8d73f2bb562e7c52bda70ba997e4739d30b4e9be9189ceb753cb1b4e1035cb7cdc3b018496da9b2b8f336b56e17b4e595a11a)
    (by decide +kernel)

theorem part_2_3_125 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 16384, 24576, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3e88390f48acaaf479c9cc70c841f042c56975d67a114f0239f1c1f9dd69edd728a4b2858d0e90715956ea6cfe1ee3a9bae1aeac9692ba50098bc3d95c18a8a456557856a4e322dfa9dae019441c1125329e2f72cc1b7ddeb44e131d87b5882fcf42ce2aa6dfaa66229e372f8cccbfc1562c9717237c63347955f1b2c5ee506f6ac4ed089c1659456957878cccb7169a262357bbce6bf18d0698ad5fe6dcb0c0c715a554ee170491bcb150d672b9ec639a5755511aa8bcd1419006afa3c361c54177a8c620ad2a92d3abe6d33d9bac988d77195ed9bf09338aae18afb54d2fee894ed312b0acf8d02ea8bd230dad10131787aa5286a7602a6da0764701b9b76c49c5eb4dacde9bce3874992be2523b17d9196e47c4aaf2c555185ee5791b6b72fa20a5fd031795d72323619042c9eab8ebc132b834104045ea79a08cf2f389ae603827058317a9e70b917af859166675695f1485e76231f4837830bcaaf1df469c263b0f2fbe349a62f5de4fb4e45caba2db2c5b3614f98b38bd32ec9bb6b0f285ea5dd54ec68a7a30bd4ac3485cfa61dc8daa5309c63b4c00b35c42af68b14a8338bd45b43f21b436fb8f50a18a8aed5afd29cb75102f515f6ae34abbab5f8bb7697346d4b76818bdca497597bd096a7b0a07d03f652dacfdc4ba912c2c7ecc545e50cb138a95955ae685e818bd2fb31f38904c761ee9b0c82f4aeeed93223)
    (by decide +kernel)

theorem part_2_3_126 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_3_127 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
