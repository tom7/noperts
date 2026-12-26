module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 79 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_344 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20008, 20016, 22568, 22576, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x105d83f1c4af2055579ee7b6636b639b4b3ccb403c2b7906176b9b000bdeba39b3c747c0bdaa9d1d8ec686d298642cab23d1fa7906174e6147cdf584ba0962c7a57b1ca23c617485aff28ec7079565e581d0995f741de3c830ba1007a2865a91b15aaccf678616e83b8f20c2e8c1a00d79bf6507590bdaae9a86dead4e358604e16a7ca5a6bc4174a2af2a4cfb2b22d0da26d31bd54f1b1e4185dc991681cecd7db6dcd81614ed25ed605e413a4e814960e5254c3add6f4e20a8f4a1708f105d455e5499f65645a1b44da637aa9e363c830ba53b5f56ba71580b636d367265d3c830baa87ef575c52cd6e6f4c3fa4150d6f2082e9213b5f56ba71580b636d367265d3c830bac773653147ee5544364b533469e4105d6618e68c26473caa1b8d869814f2082ef410aadd58ee6ca628f9caa88a0bc82741216c9c96b191e35971600427d7e90878f20c2ee0e99f38eb6e58ecc43f8c60df8d85e413bd042ab7563b9b298a3e72aa2282f209de82155bab1dcd94c51f395511417904e957fdb2d79836d27b191e5ba534f2082e90012d7adb03c58d7179baae43c830bb175e321a8c6e5d462954a2a3237902eb)
    (by decide +kernel)

theorem part_0_0_345 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22560, 22576, 16386, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc442f37a10a3fe4db776bab2df744500a3f3827902ec)
    (by decide +kernel)

theorem part_0_0_346 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22576, 22592, 16384, 16386, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe833482f1aad6771d3806ecb9c7d2e3b4d72636f20c2ec)
    (by decide +kernel)

theorem part_0_0_347 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22576, 22592, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3d5b26c2d6dcdd0d12bb506f6c40b9b63cef4e374e1267637902ef5d2a0b893d36396ede2b9cb7a23c61740307f87cc6e57abc5d37eaf25e4185df002a1e584d4aa64419f9c242f20ddbc30eac906f22a88)
    (by decide +kernel)

theorem part_0_0_348 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20008, 22576, 22592, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4613c6001cdd1591112626f1ca0bc83754a6e79b58fb18b9b81baebce5d2de4185d2cce9f5de0844a95ef604d69aaab7906174b4e9d770812a5f181d6aab979061741e833482f1aace67861b282e12ad2498ef352986de4185d8b110bcd4eadf61aec715602b62db49670995e3c830bbeac52acd6cbd8ed464a0cdb1443617906ef5d30ad1d513789f2b027c2bea23c61742f3b956c84b415823d57a3b2f20c2eefb146e0198639a30991cf2a8a0bc8277a08556eac773653147ce5544505e413a4aa3efdd85fb07721b7721b52f20c2e8c0050e72471da6c93165f75e928b0bc837403d066905e355a37dc034103b16328d6673b9e958b79061761)
    (by decide +kernel)

end CompactNopert231

end
