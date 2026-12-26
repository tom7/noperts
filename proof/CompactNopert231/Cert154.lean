module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 154 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_14 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 16384, 32768, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x384c661e777b1dec7818e95074d6d3665446204fc4e76d1fc4a10554e8bf8f8374685335ad3cd7c81aa13ff08bce6cd0e8fc627b52ff499ad7ce5c1c6992fb06391ab3d8a1065b3560ace07d9e20aad6fa750eeeea8c6ac4ec4cb8705c3b6b30418a2a5dfae755d13cab492362b0badd4819eea4a88b8b44e803a3471a2accac939385ab3ba8b8cd1ed05b2e7aeb25a756a5b6a22d59852ccebd9b19db5b5248f2b56628a56fc3328f418ace2862d33a968666afde625a81851719d8aa68af6712c42c5a675c70e222e23b48e1bd8e76d02f6a5d809c0f79c51f7144f6b1dcdfd49a712ad382e0d38dd7040b4eaf23d545dd1b4e50ba9bea2382dda9f911191c3071def25accccbe7572584740c57bdf8ce266ab9ed72cd2c8ad3942eeb5e5a1b8c555c451c468b8)
    (by decide +kernel)

theorem part_2_0_15 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x384c661e761b166d5a27ddf01a5da711ef6dafcaae7c9524b38b9a7b5dfc5f33663ef871561bac59cf39453f009c4af6c66dab5e8571c8eb8378e6831b8aab8e76dde30791e47753d96311cd38e531a85c3bbbeef185ccdcc1eae6882e9df471e2827317f86cf4141835b0e75dc412a67b5a4f694c43b9a4752cfbad978d38a8a2734eeb2c8ed3544be4d23235b209cd3bad347ef103d6ad8ae7613dcd7f97ab3e35d39b4e255470e092e23b8eedcd814ee92fa64bacdc928a570eb67ded5f12b41b52575a8e3d6eea16836a4aea53b588215767794b268dd59f799666d608164e695d6af6190a695567e029e7d4b372aa3870dad32e691895457b6c386cd0b81d6f6eab7770cdc91cae370512e1ddbbe86b7b48d9996325c313ae17df710da30aaf2eeb82cb33355b5bea36a92195a25c468b8)
    (by decide +kernel)

theorem part_2_0_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x384c661e7773ba35c4de7b609392caab8a6e59bfc17edb2644a2f752f4a609392d0ab6d9aca730b42165133ae1cd64ab30b5d2c9262bfdd7cd9968df07ade8b944aebb33c63d0aae515532c2d02bb59adb6c634a2b762f6c71db373d172419d665a67edc76a2e5143af372e949328add69a8e1c125c399edc2da938197feb8263f0f2e9bea176abd21130dfec6c9b6b1be19a6d563ecc2469c555dd262724075b3ad69d84b5d78c90734ae1a43f6bf231c5a72bb1170e23bd1ce7121394524b48dd2c7fc1c33f2078fda7fed8b2ac4e1ac4c56375970eddafa6ee2c80da8e4d4bfeed9c37638ec78b42b6a79452e96daff528989d54b55b724da51aac5ffb18ad33d68fa93572c78b52594f2bf94d313aa1ef96d76c6989c4eaa8135d178d86eb160c52275b77d912c5aab5dd7d374331339680c73c64bcccc3bee6343aa4c9bb65a64d39876bbd2526c0f4a740a29452e968c6e14705c468b8)
    (by decide +kernel)

theorem part_2_0_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
